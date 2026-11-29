import tutorial from "./tutorial.ccgo?raw";

export const defaultExample = "tutorial";

export const examples = {
  tutorial: {
    title: "Tutorial · from functions to proofs",
    filename: "tutorial.ccgo",
    startAtTop: true,
    wordWrap: "on",
    source: tutorial,
  },
  identity: {
    title: "Identity · one open goal",
    source: `package playground

// A type and a value of that type, in one parameter list.
func Identity(T Type, value T) T {
    return ?
}

// Independent definitions still check below an open goal.
var answer int = 42
`,
  },
  imports: {
    title: "Imports · an unfinished dependency",
    filename: "main.ccgo",
    files: {
      "ccgo.mod": "module example.com/proofs\n",
      "main.ccgo": `package demo

// This import stays incomplete until every proof in logic is checked.
// Follow its reported origin, replace the goal with x, then return here.
import "example.com/proofs/logic"

var answer int = logic.Identity(42)
`,
      "logic/identity.ccgo": `package logic

func Identity(T Type, x T) T {
    return ?
}
`,
    },
  },
  swap: {
    title: "Multiple results · swap",
    source: `package playground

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
  },
  dependent: {
    title: "Dependent types · two branches",
    source: `package playground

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
  },
  proofs: {
    title: "Propositions · implication",
    source: `package playground

// A proof of implication is a function between proofs.
type Implies(P Prop, Q Prop) func(P) Q

func ApplyProof(P Prop, Q Prop, implication Implies(P, Q), proof P) Q {
    return ?
}
`,
  },
  errors: {
    title: "Diagnostics · keep checking",
    source: `package playground

// The underline points at the mismatching value.
var wrong int = "hello"

// A local error does not stop independent later definitions.
func Identity(T Type, value T) T {
    return value
}

var answer int = Identity(42)
var message string = Identity("still checked")
`,
  },
  complete: {
    title: "Complete · polymorphic functions",
    source: `package playground

type Endomorphism(T Type) func(T) T

func Identity(T Type, value T) T {
    return value
}

var increment Endomorphism(int) = func(n int) int {
    return n + 1
}

var answer int = increment(Identity(41))
var message string = Identity("hello, ccgo")
`,
  },
};
