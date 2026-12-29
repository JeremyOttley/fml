package types

import (
	"encoding/csv"
	"encoding/json"
	"fml/internal/ast"
	"fml/internal/token"
	"fmt"
	"math"
	"os"
	"path/filepath"
	"sort"
	"strconv"
	"strings"
)

func (c *Checker) resolveProviderPath(rawPath string) (string, error) {
	if rawPath == "" {
		return "", fmt.Errorf("empty type provider path")
	}
	if strings.ContainsRune(rawPath, 0) {
		return "", fmt.Errorf("invalid type provider path %q: contains NUL byte", rawPath)
	}
	if c.AllowExternalProviderPaths {
		if c.BaseDir != "" && !filepath.IsAbs(rawPath) {
			return filepath.Clean(filepath.Join(c.BaseDir, rawPath)), nil
		}
		return filepath.Clean(rawPath), nil
	}
	if filepath.IsAbs(rawPath) {
		return "", fmt.Errorf("type provider path %q must be relative to base directory", rawPath)
	}
	if c.BaseDir == "" {
		cleaned := filepath.Clean(rawPath)
		if cleaned == ".." || strings.HasPrefix(cleaned, ".."+string(filepath.Separator)) || filepath.IsAbs(cleaned) {
			return "", fmt.Errorf("type provider path %q escapes base directory", rawPath)
		}
		if c.ReadFile != nil {
			return cleaned, nil
		}
		baseAbs, err := filepath.Abs(".")
		if err != nil {
			return "", fmt.Errorf("cannot resolve base directory: %w", err)
		}
		baseAbs = filepath.Clean(baseAbs)
		candidate := filepath.Clean(filepath.Join(baseAbs, cleaned))
		rel, err := filepath.Rel(baseAbs, candidate)
		if err != nil || rel == ".." || strings.HasPrefix(rel, ".."+string(filepath.Separator)) || filepath.IsAbs(rel) {
			return "", fmt.Errorf("type provider path %q escapes base directory", rawPath)
		}
		if err := checkSymlinkContainment(baseAbs, candidate, rawPath); err != nil {
			return "", err
		}
		return candidate, nil
	}

	baseAbs, err := filepath.Abs(c.BaseDir)
	if err != nil {
		return "", fmt.Errorf("cannot resolve base directory %q: %w", c.BaseDir, err)
	}
	baseAbs = filepath.Clean(baseAbs)
	candidate := filepath.Clean(filepath.Join(baseAbs, rawPath))
	rel, err := filepath.Rel(baseAbs, candidate)
	if err != nil || rel == ".." || strings.HasPrefix(rel, ".."+string(filepath.Separator)) || filepath.IsAbs(rel) {
		return "", fmt.Errorf("type provider path %q escapes base directory", rawPath)
	}
	if c.ReadFile == nil {
		if err := checkSymlinkContainment(baseAbs, candidate, rawPath); err != nil {
			return "", err
		}
	}
	return candidate, nil
}

func checkSymlinkContainment(baseAbs, candidate, rawPath string) error {
	evalBase, err := filepath.EvalSymlinks(baseAbs)
	if err != nil {
		return nil
	}
	evalTarget, err := filepath.EvalSymlinks(candidate)
	if err != nil {
		return nil
	}
	rel, err := filepath.Rel(evalBase, evalTarget)
	if err != nil || rel == ".." || strings.HasPrefix(rel, ".."+string(filepath.Separator)) || filepath.IsAbs(rel) {
		return fmt.Errorf("type provider path %q escapes base directory via symlink", rawPath)
	}
	return nil
}

func (c *Checker) readProviderFile(rawPath string) ([]byte, error) {
	resolved, err := c.resolveProviderPath(rawPath)
	if err != nil {
		return nil, err
	}
	if c.ReadFile != nil {
		return c.ReadFile(resolved)
	}
	return os.ReadFile(resolved)
}

func (c *Checker) inferTypeProvider(id ast.NodeID, n ast.Node) (TypeID, error) {
	typeName := token.StringID(n.Data)
	provNode := c.AST.Get(ast.NodeID(n.Left))
	provName := c.AST.Strings.String(token.StringID(provNode.Data))
	if n.Right == 0 {
		return NoType, fmt.Errorf("type provider %s (%s): missing schema argument",
			c.AST.Strings.String(typeName), provName)
	}
	argNode := c.AST.Get(ast.NodeID(n.Right))
	if argNode.Kind != ast.KindString {
		return NoType, fmt.Errorf("type provider %s (%s): schema argument must be a string literal",
			c.AST.Strings.String(typeName), provName)
	}
	argStr := c.AST.Strings.String(token.StringID(argNode.Data))

	switch provName {
	case "JsonProvider":
		// handled below
	case "CsvProvider":
		return c.inferCsvTypeProvider(id, typeName, argStr)
	case "EnvProvider":
		return c.inferEnvTypeProvider(id, typeName, argStr)
	default:
		return NoType, fmt.Errorf("unknown type provider %q (supported providers: JsonProvider, CsvProvider, EnvProvider)", provName)
	}

	rawJSON := strings.TrimSpace(argStr)
	if !strings.HasPrefix(rawJSON, "{") {
		b, err := c.readProviderFile(argStr)
		if err != nil {
			return NoType, fmt.Errorf("type provider %s: cannot read schema %q: %w",
				c.AST.Strings.String(typeName), argStr, err)
		}
		rawJSON = string(b)
	}

	dec := json.NewDecoder(strings.NewReader(rawJSON))
	dec.UseNumber()
	var obj map[string]any
	if err := dec.Decode(&obj); err != nil {
		return NoType, fmt.Errorf("type provider %s: invalid JSON schema: %w",
			c.AST.Strings.String(typeName), err)
	}

	c.ProviderSchemas[typeName] = rawJSON
	recTy := c.synthesizeJSONRecord(typeName, obj)

	typeStr := c.AST.Strings.String(typeName)
	parseTy := c.Types.Add(TypeNode{Kind: TyArrow, Left: uint32(TypeString), Right: uint32(recTy)})
	c.defineGlobal(c.AST.Strings.InternString(typeStr+".Parse"), Binding{Scheme: TypeScheme{Body: parseTy}})
	c.defineGlobal(c.AST.Strings.InternString(typeStr+".Load"), Binding{Scheme: TypeScheme{Body: parseTy}})
	c.defineGlobal(c.AST.Strings.InternString(typeStr+".Sample"), Binding{Scheme: TypeScheme{Body: recTy}})

	return c.recordNodeType(id, TypeUnit), nil
}

func (c *Checker) inferCsvTypeProvider(id ast.NodeID, typeName token.StringID, argStr string) (TypeID, error) {
	rawCSV := strings.TrimSpace(argStr)
	if !strings.Contains(rawCSV, ",") && !strings.Contains(rawCSV, "\n") {
		b, err := c.readProviderFile(argStr)
		if err != nil {
			return NoType, fmt.Errorf("CsvProvider %s: cannot read %q: %w", c.AST.Strings.String(typeName), argStr, err)
		}
		rawCSV = string(b)
	}
	records, err := csv.NewReader(strings.NewReader(strings.TrimSpace(rawCSV))).ReadAll()
	if err != nil || len(records) == 0 {
		return NoType, fmt.Errorf("CsvProvider %s: invalid or empty CSV schema", c.AST.Strings.String(typeName))
	}
	headers := records[0]
	dataRows := records[1:]

	fNames := make([]token.StringID, len(headers))
	fTypes := make([]TypeID, len(headers))
	for i, h := range headers {
		col := strings.TrimSpace(h)
		fid := c.AST.Strings.InternString(col)
		fNames[i] = fid
		colTy := NoType
		for _, row := range dataRows {
			cell := ""
			if i < len(row) {
				cell = strings.TrimSpace(row[i])
			}
			colTy = mergeCsvScalarType(colTy, inferScalarStringType(cell))
		}
		if colTy == NoType {
			colTy = TypeString
		}
		fTypes[i] = colTy
		c.setFieldToRec(fid, typeName)
	}
	rowTy := c.Types.Add(TypeNode{Kind: TyRecord, Name: typeName})
	for i, fName := range fNames {
		c.Types.SetRowField(rowTy, fName, fTypes[i])
	}
	c.setRecord(typeName, RecordInfo{RecordType: rowTy, FieldNames: fNames, FieldTypes: fTypes})
	c.setNamedType(typeName, rowTy)

	listTy := c.Types.Add(TypeNode{Kind: TyList, Left: uint32(rowTy)})
	typeStr := c.AST.Strings.String(typeName)
	parseTy := c.Types.Add(TypeNode{Kind: TyArrow, Left: uint32(TypeString), Right: uint32(listTy)})
	c.defineGlobal(c.AST.Strings.InternString(typeStr+".Parse"), Binding{Scheme: TypeScheme{Body: parseTy}})
	c.defineGlobal(c.AST.Strings.InternString(typeStr+".Load"), Binding{Scheme: TypeScheme{Body: parseTy}})
	c.defineGlobal(c.AST.Strings.InternString(typeStr+".Sample"), Binding{Scheme: TypeScheme{Body: listTy}})
	return c.recordNodeType(id, TypeUnit), nil
}

func mergeCsvScalarType(a, b TypeID) TypeID {
	if a == NoType {
		return b
	}
	if b == NoType || a == b {
		return a
	}
	if (a == TypeInt && b == TypeFloat) || (a == TypeFloat && b == TypeInt) {
		return TypeFloat
	}
	return TypeString
}

func (c *Checker) inferEnvTypeProvider(id ast.NodeID, typeName token.StringID, argStr string) (TypeID, error) {
	rawEnv := strings.TrimSpace(argStr)
	if !strings.Contains(rawEnv, "=") {
		b, err := c.readProviderFile(argStr)
		if err != nil {
			return NoType, fmt.Errorf("EnvProvider %s: cannot read %q: %w", c.AST.Strings.String(typeName), argStr, err)
		}
		rawEnv = string(b)
	}
	var fNames []token.StringID
	var fTypes []TypeID
	for _, line := range strings.Split(rawEnv, "\n") {
		trimmed := strings.TrimSpace(line)
		if trimmed == "" || strings.HasPrefix(trimmed, "#") {
			continue
		}
		idx := strings.IndexByte(trimmed, '=')
		if idx <= 0 {
			continue
		}
		key := strings.TrimSpace(trimmed[:idx])
		valStr := strings.Trim(strings.TrimSpace(trimmed[idx+1:]), `"'`)
		fid := c.AST.Strings.InternString(key)
		fNames = append(fNames, fid)
		fTypes = append(fTypes, inferScalarStringType(valStr))
		c.setFieldToRec(fid, typeName)
	}
	recTy := c.Types.Add(TypeNode{Kind: TyRecord, Name: typeName})
	for i, fName := range fNames {
		c.Types.SetRowField(recTy, fName, fTypes[i])
	}
	c.setRecord(typeName, RecordInfo{RecordType: recTy, FieldNames: fNames, FieldTypes: fTypes})
	c.setNamedType(typeName, recTy)

	typeStr := c.AST.Strings.String(typeName)
	parseTy := c.Types.Add(TypeNode{Kind: TyArrow, Left: uint32(TypeString), Right: uint32(recTy)})
	c.defineGlobal(c.AST.Strings.InternString(typeStr+".Parse"), Binding{Scheme: TypeScheme{Body: parseTy}})
	c.defineGlobal(c.AST.Strings.InternString(typeStr+".Load"), Binding{Scheme: TypeScheme{Body: parseTy}})
	c.defineGlobal(c.AST.Strings.InternString(typeStr+".Sample"), Binding{Scheme: TypeScheme{Body: recTy}})
	return c.recordNodeType(id, TypeUnit), nil
}

func inferScalarStringType(s string) TypeID {
	if s == "true" || s == "false" {
		return TypeBool
	}
	if _, err := strconv.ParseInt(s, 10, 64); err == nil {
		return TypeInt
	}
	if strings.ContainsAny(s, ".eE") {
		if f, err := strconv.ParseFloat(s, 64); err == nil && !math.IsNaN(f) && !math.IsInf(f, 0) {
			return TypeFloat
		}
	}
	return TypeString
}

func (c *Checker) synthesizeJSONRecord(recName token.StringID, obj map[string]any) TypeID {
	return c.synthesizeJSONRecordFromObjects(recName, []map[string]any{obj})
}

func (c *Checker) synthesizeJSONRecordFromObjects(recName token.StringID, objs []map[string]any) TypeID {
	keyCounts := make(map[string]int)
	for _, obj := range objs {
		for k := range obj {
			keyCounts[k]++
		}
	}
	keys := make([]string, 0, len(keyCounts))
	for k := range keyCounts {
		keys = append(keys, k)
	}
	sort.Strings(keys)

	recPrefix := c.AST.Strings.String(recName)
	fNames := make([]token.StringID, len(keys))
	fTypes := make([]TypeID, len(keys))
	for i, k := range keys {
		fID := c.AST.Strings.InternString(k)
		fNames[i] = fID
		fieldPrefix := recPrefix + "_" + k
		var merged TypeID
		for _, obj := range objs {
			v, exists := obj[k]
			if !exists {
				continue
			}
			vt := c.inferJSONValueType(fieldPrefix, v)
			if merged == NoType {
				merged = vt
			} else {
				merged = c.mergeJSONTypes(merged, vt)
			}
		}
		if merged == NoType {
			merged = c.Types.Add(TypeNode{Kind: TyOption, Left: uint32(c.Types.FreshVar())})
		} else if keyCounts[k] < len(objs) && c.Types.Nodes[c.Types.Find(merged)].Kind != TyOption {
			merged = c.Types.Add(TypeNode{Kind: TyOption, Left: uint32(merged)})
		}
		fTypes[i] = merged
		c.setFieldToRec(fID, recName)
	}
	recTy := c.Types.Add(TypeNode{Kind: TyRecord, Name: recName})
	for i, fName := range fNames {
		c.Types.SetRowField(recTy, fName, fTypes[i])
	}
	c.setRecord(recName, RecordInfo{RecordType: recTy, FieldNames: fNames, FieldTypes: fTypes})
	c.setNamedType(recName, recTy)
	return recTy
}

func (c *Checker) mergeJSONTypes(a, b TypeID) TypeID {
	ra := c.Types.Find(a)
	rb := c.Types.Find(b)
	if ra == rb {
		return ra
	}
	na := c.Types.Nodes[ra]
	nb := c.Types.Nodes[rb]
	if na.Kind == TyOption && nb.Kind == TyOption {
		inner := c.mergeJSONTypes(TypeID(na.Left), TypeID(nb.Left))
		return c.Types.Add(TypeNode{Kind: TyOption, Left: uint32(inner)})
	}
	if na.Kind == TyOption {
		inner := c.mergeJSONTypes(TypeID(na.Left), rb)
		return c.Types.Add(TypeNode{Kind: TyOption, Left: uint32(inner)})
	}
	if nb.Kind == TyOption {
		inner := c.mergeJSONTypes(ra, TypeID(nb.Left))
		return c.Types.Add(TypeNode{Kind: TyOption, Left: uint32(inner)})
	}
	if na.Kind == TyVar {
		return rb
	}
	if nb.Kind == TyVar {
		return ra
	}
	if (na.Kind == TyInt && nb.Kind == TyFloat) || (na.Kind == TyFloat && nb.Kind == TyInt) {
		return TypeFloat
	}
	if na.Kind == TyList && nb.Kind == TyList {
		inner := c.mergeJSONTypes(TypeID(na.Left), TypeID(nb.Left))
		return c.Types.Add(TypeNode{Kind: TyList, Left: uint32(inner)})
	}
	return c.Types.FreshVar()
}

func (c *Checker) inferJSONValueType(prefix string, val any) TypeID {
	switch v := val.(type) {
	case nil:
		return c.Types.Add(TypeNode{Kind: TyOption, Left: uint32(c.Types.FreshVar())})
	case json.Number:
		if _, err := strconv.ParseInt(v.String(), 10, 64); err == nil {
			return TypeInt
		}
		return TypeFloat
	case float64:
		return TypeFloat
	case string:
		return TypeString
	case bool:
		return TypeBool
	case []any:
		if len(v) == 0 {
			return c.Types.Add(TypeNode{Kind: TyList, Left: uint32(c.Types.FreshVar())})
		}
		// Check if all non-nil elements are JSON objects so we merge their fields into one record schema.
		allObjects := true
		hasNil := false
		var objs []map[string]any
		for _, elem := range v {
			if elem == nil {
				hasNil = true
				continue
			}
			if m, ok := elem.(map[string]any); ok {
				objs = append(objs, m)
			} else {
				allObjects = false
				break
			}
		}
		if allObjects && len(objs) > 0 {
			subName := c.AST.Strings.InternString(prefix + "_elem")
			elemTy := c.synthesizeJSONRecordFromObjects(subName, objs)
			if hasNil {
				elemTy = c.Types.Add(TypeNode{Kind: TyOption, Left: uint32(elemTy)})
			}
			return c.Types.Add(TypeNode{Kind: TyList, Left: uint32(elemTy)})
		}
		elemTy := c.inferJSONValueType(prefix+"_elem", v[0])
		for i := 1; i < len(v); i++ {
			elemTy = c.mergeJSONTypes(elemTy, c.inferJSONValueType(prefix+"_elem", v[i]))
		}
		return c.Types.Add(TypeNode{Kind: TyList, Left: uint32(elemTy)})
	case map[string]any:
		subName := c.AST.Strings.InternString(prefix)
		return c.synthesizeJSONRecord(subName, v)
	default:
		return c.Types.Add(TypeNode{Kind: TyOption, Left: uint32(c.Types.FreshVar())})
	}
}
