import adventDec1 from "./advent/dec-1.ccgo?raw";
import adventDec2 from "./advent/dec-2.ccgo?raw";
import adventDec3 from "./advent/dec-3.ccgo?raw";
import adventDec5 from "./advent/dec-5.ccgo?raw";
import adventDec6 from "./advent/dec-6.ccgo?raw";
import adventDec7 from "./advent/dec-7.ccgo?raw";
import adventDec8 from "./advent/dec-8.ccgo?raw";
import adventInterlude from "./advent/interlude.ccgo?raw";
import adventDec10 from "./advent/dec-10.ccgo?raw";
import adventDec12 from "./advent/dec-12.ccgo?raw";
import adventDec13 from "./advent/dec-13.ccgo?raw";
import adventDec14 from "./advent/dec-14.ccgo?raw";
import adventDec15 from "./advent/dec-15.ccgo?raw";
import adventDec16 from "./advent/dec-16.ccgo?raw";
import adventDec17 from "./advent/dec-17.ccgo?raw";
import adventOopsies from "./advent/oopsies.ccgo?raw";
import tutorial from "./tutorial.ccgo?raw";
import leanTutorial from "./lean-tutorial.ccgo?raw";
import tacticExtensions from "./tactic-extensions.ccgo?raw";
import lean4 from "./lean4.lean?raw";
import mathlib from "./mathlib.lean?raw";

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

// Fingerprints retire untouched browser copies without shipping the old demos.
export const retiredExamples = {
  identity: ["06ef8c66859daab74e218bea4dcaf8a36fd3b841d9c86b5ef12d892f42e6f8de"],
  swap: ["b7d6884cc5b4cb465b624e4a283b24b577ba97cbce39be6806068ad274a33ffe"],
  dependent: ["4652e219453d2015cae3c4ba255882200ecd4df3667d956ca16f94fb92983fc3"],
  proofs: ["b96321acd9d0478cd9027d54620a3836bb7f4a4bc2800a76ea0c4eaeda4e6180"],
  errors: ["d797d330e2a60234102c6ff03c138cf79006ef359bdd1dfc8ea8a6295f066463"],
  complete: ["a58de88af8bda25496f563b1279ad7c72de681267a2fc441f82c1b355897cdc1"],
};

export const examples = {
  mathlib: {
    filename: "mathlib.lean",
    source: mathlib,
    startAtTop: true,
    wordWrap: "on",
  },
  lean4: {
    filename: "lean4.lean",
    source: lean4,
    startAtTop: true,
    wordWrap: "on",
  },
  tutorial: {
    module: "example.com/ccgo/tutorial",
    filename: "tutorial.ccgo",
    startAtTop: true,
    wordWrap: "on",
    source: tutorial,

    // Recognize untouched older tutorials when migrating browser drafts.
    previousVersions: [
      "bebe2737c2e77213d44295187ad9daf092d27b938c39b60703f948f9babd2ef3",
      "1dd45d5cadc895526ba6bd3ef731125397d893e81f116d5631a644b9e371c909",
      "f99530ba26c47502cf131d0750c651b8d8828f68860c53619dde2df915588c52",
      "9ee0bf0f6f291de408468f41a204ec3a12015311471846792c9319d70bc84caf",
      "ec1a3cca5219e4f6546230464600477135eec4c4b54032065496ddf28ae2c223",
      "8957c4ab2d6d5aa88a68e7ab30c95d1e42f1b23853483c0ab685e72ddc59efc4",
      "edb417eb2abfc3c5ef221aa7b78bf3154a621d473018b9000399b64fcdfa3a73",
      "b73f485bf2939a90797e289120d8ed57e5c6610a39f7214f85416f310e82c759",
      "c60a3ae4004c34019a4b698320f1a6796025f22e209135554af5660df7c18a2f",
      "fed5ba6fc221c50272078746520dcb70cc91155d598a23fd57c370ae7039e84a",
      "8ca0708fa3afdd5c59514d7c43829c137b9c4809ca3be78f1c19cd2094d43bc8",
    ],
  },
  "lean-tutorial": {
    module: "example.com/ccgo/lean-tutorial",
    filename: "lean-tutorial.ccgo",
    startAtTop: true,
    wordWrap: "on",
    source: leanTutorial,
    previousVersions: [
      "e5b67f49744272129f5e8bce25e034d7478b300af9bdf8484b59587a602d33bb",
      "71243bad90657c595801dc7cb95e003d9c9a74beab07869bd945c6faeb5d44f8",
    ],
  },
  "tactic-extensions": {
    module: "example.com/ccgo/tactic-extensions",
    filename: "tactic-extensions.ccgo",
    startAtTop: true,
    wordWrap: "on",
    source: tacticExtensions,
  },
  advent: {
    renamedFiles: { "day-2.ccgo": "dec-1.ccgo" },
    files: {
      "ccgo.mod": "module example.com/advent\n",
      "dec-1.ccgo": adventDec1,
      "dec-2.ccgo": adventDec2,
      "dec-3.ccgo": adventDec3,
      "dec-5.ccgo": adventDec5,
      "dec-6.ccgo": adventDec6,
      "dec-7.ccgo": adventDec7,
      "dec-8.ccgo": adventDec8,
      "interlude.ccgo": adventInterlude,
      "dec-10.ccgo": adventDec10,
      "dec-12.ccgo": adventDec12,
      "dec-13.ccgo": adventDec13,
      "dec-14.ccgo": adventDec14,
      "dec-15.ccgo": adventDec15,
      "dec-16.ccgo": adventDec16,
      "dec-17.ccgo": adventDec17,
      "oopsies.ccgo": adventOopsies,
    },
    startAtTop: true,
    wordWrap: "on",
  },
  riemann: {
    files: riemannFiles,
    openByDefault: ["riemann.ccgo"],
    startAtTop: true,
    wordWrap: "on",
  },
  imports: {
    files: {
      "ccgo.mod": "module example.com/proofs\n",
      "main.ccgo": `package demo

// This import stays incomplete until every proof in logic is checked.
// Click its orange marker on the right, replace the goal with x, then return here.
import "example.com/proofs/logic"

const answer int = logic.Identity(42)
`,
      "logic/identity.ccgo": `package logic

func Identity(T Type, x T) T {
    return ?
}
`,
    },
  },
};
