package typecheck

import "github.com/sttts/ccgo/core"

// The elaborator uses the functional core through these local type aliases.
type application = core.Application
type arrayProjection = core.ArrayProjection
type arrayType = core.ArrayType
type arrayValue = core.ArrayValue
type choice = core.Choice
type constructor = core.Constructor
type constructorValue = core.ConstructorValue
type dataDefinition = core.DataDefinition
type dataType = core.DataType

var display = core.Display

type fieldProjection = core.FieldProjection

var freshIdentity = core.FreshIdentity

type functionType = core.FunctionType
type functionValue = core.FunctionValue
type hole = core.Hole

var isLevel = core.IsLevel

type kernel = core.Kernel
type levelConstant = core.LevelConstant
type levelPlus = core.LevelPlus
type literal = core.Literal
type matchArm = core.MatchArm
type matchValue = core.MatchValue
type meta = core.Meta
type multipleType = core.MultipleType
type multipleValue = core.MultipleValue
type operation = core.Operation
type parameter = core.Parameter
type primitive = core.Primitive
type recordType = core.RecordType
type recordValue = core.RecordValue
type resultProjection = core.ResultProjection
type term = core.Term

var uncertain = core.Uncertain
var uncertainty = core.Uncertainty

type universe = core.Universe
type unknown = core.Unknown
type variable = core.Variable
