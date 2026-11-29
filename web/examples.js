import tutorial from "./tutorial.ccgo?raw";

const riemannFiles = Object.fromEntries(
  Object.entries(
    import.meta.glob("./riemann/**/*", {
      eager: true,
      query: "?raw",
      import: "default",
    }),
  ).map(([name, source]) => [name.slice("./riemann/".length), source]),
);

export const defaultExample = "tutorial";

export const examples = {
  tutorial: {
    filename: "tutorial.ccgo",
    startAtTop: true,
    wordWrap: "on",
    source: tutorial,

    // Exact hashes identify untouched tutorials published before inductive checking.
    previousVersions: [
      "edb417eb2abfc3c5ef221aa7b78bf3154a621d473018b9000399b64fcdfa3a73",
      "b73f485bf2939a90797e289120d8ed57e5c6610a39f7214f85416f310e82c759",
      "c60a3ae4004c34019a4b698320f1a6796025f22e209135554af5660df7c18a2f",
      "fed5ba6fc221c50272078746520dcb70cc91155d598a23fd57c370ae7039e84a",
      "8ca0708fa3afdd5c59514d7c43829c137b9c4809ca3be78f1c19cd2094d43bc8",
    ],
  },
  riemann: {
    files: riemannFiles,
    openByDefault: ["riemann.ccgo"],
    startAtTop: true,
    wordWrap: "on",
  },
  identity: {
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
    files: {
      "ccgo.mod": "module example.com/proofs\n",
      "main.ccgo": `package demo

// This import stays incomplete until every proof in logic is checked.
// Click its orange marker on the right, replace the goal with x, then return here.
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
    source: `package playground

// A proof of implication is a function between proofs.
type Implies(P Prop, Q Prop) func(P) Q

func ApplyProof(P Prop, Q Prop, implication Implies(P, Q), proof P) Q {
    return ?
}
`,
  },
  errors: {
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
