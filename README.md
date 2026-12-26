# Lean proof for "Star coloring graphs without the smallest two-branched tree"

Lean 4 with Mathlib (both v4.37.0-rc1). No `sorry`, no extra hypothesis. The only axioms are Lean's three standard ones (`propext`, `Classical.choice`, `Quot.sound`).

## What is proved

`tree` is the tree with seven vertices: a path with three vertices and two further leaves at each end. `tree.Free G` says that `G` has no subgraph isomorphic to it, induced or not. `IsStarColoring` says that the coloring is proper and that every path on four vertices has at least three colors (`StarSix/Defs.lean`).

| Paper | Statement | In Lean (`StarSix.`) |
|---|---|---|
| Theorem 1 | A finite graph without the tree has an auxiliary graph Q between G and its square, with property (a) on paths and at most five neighbors for some vertex of every nonempty set (b) | `auxiliary_graph` |
| Corollary 2 | It has a star coloring from any lists of six colors | `star_list_coloring` |
| Corollary 2, sharpness | The complete graph on six vertices doesn't contain the tree and has no star coloring with five colors | `six_sharp` |

Everything the paper states as a theorem is covered. The computer check in the paper is separate, and the proof doesn't depend on it.

## Where the proof is

| File | Content |
|---|---|
| `Defs` | The tree and star colorings |
| `Nbh` | Lemma 3 and Lemma 4: neighborhoods and linked vertices |
| `Greedy` | The graph Q from the protected sets, Lemma 5, greedy coloring |
| `Local`, `Cases` | The three cases, for one component of the high vertices |
| `Main` | The components put together, and the theorems |
| `Agree` | Comparison with the second translation |

The third case (a vertex of degree at least five) follows a longer argument than the one now in the paper.

## How it was checked

- All files compiled from an empty output folder: `logs/build.log`, with the output of `#print axioms` at the end. The statements in full with their axioms: `logs/axioms.txt`. GitHub repeats the build and this comparison on every push.
- A second checker, [nanoda](https://github.com/ammkrn/nanoda_lib) (Rust, separate from Lean's kernel), accepted all 7,271 declarations that the theorems depend on: `logs/nanoda.log`. As a control, it refused a copy in which one statement had been swapped: `logs/nanoda-control-refused.log`.

## Do the Lean statements say what the paper says?

`StarSix/Agree.lean` starts with definitions and statements that another model (Google's Gemini) wrote from the text of the results alone, without seeing these files. Below them it is proved that they follow from the theorems here (`Outside.theorem_1`, `Outside.theorem_2`). Only the import line of that text was changed.

## Build

Lean 4.37.0-rc1 and Mathlib v4.37.0-rc1 (`lean-toolchain`, `lake-manifest.json`):

```
lake exe cache get
lake build
```

## Credit

The question for lists is due to I. Choi, R. Kim and B. Park, the general bound to B. Park and Y. Sano (arXiv:2612.10953). The theorem and its first proof were found by OpenAI's GPT. The proof in Lean was written by Anthropic's Claude, the text in `StarSix/Agree.lean` above the comparison by Google's Gemini. The paper says more on how AI models were used.

## Licence

Apache 2.0, see [LICENSE](LICENSE).
