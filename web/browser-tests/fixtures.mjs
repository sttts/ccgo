// Small source programs used only by browser regression tests.
export const tutorialGoalCount = 34;
export const tutorialStatus = `${tutorialGoalCount} open goals`;

export const sources = {
  identity: `package playground

// A type and a value of that type, in one parameter list.
func Identity(T Type, value T) T {
    return ?
}

// Independent definitions still check below an open goal.
var answer int = 42
`,
  dependent: `package playground

// Compute a type from a boolean.
func Select(b bool, A Type, B Type) Type {
    switch b {
    case true: return A
    case false: return B
    }
}

// Each branch has its own expected type and refined context.
func Identity(b bool, value Select(b, int, string)) Select(b, int, string) {
    switch b {
    case true: return ?
    case false: return ?
    }
}
`,
  swap: `package playground

// Return values retain their order and their dependent types.
func Swap(A, B Type, a A, b B) (B, A) {
    return b, a
}

var text, number = Swap(42, "hello")

// A multiple-valued call can supply another call's argument list.
func Keep(text string, number int) string {
    return text
}

var message string = Keep(Swap(42, "hello"))
`,
};
