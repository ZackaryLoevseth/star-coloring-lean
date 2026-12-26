# Lean proof for "Star coloring graphs without the smallest two-branched tree"

Paper: Zackary Loevseth, *Star coloring graphs without the smallest two-branched tree*, [hexagon:2612.08752](https://hexagonmath.org/2612.08752).

Lean 4 with Mathlib (both v4.37.0-rc1). No `sorry`, no extra hypothesis. The only axioms are Lean's three standard ones (`propext`, `Classical.choice`, `Quot.sound`).

Read `Challenge.lean` first: it holds the statements and all definitions that they need, and imports only Mathlib. `Solution.lean` proves the same statements from the library `StarSix`. `scripts/verify-comparator.sh` compares the two files with `lake comparator`; GitHub runs it on every change. `formalization.yaml` describes the project for the [Palomar](https://palomar-registry.org/) registry.

## What is proved

`tree` is the tree with seven vertices: a path with three vertices and two further leaves at each end. `tree.Free G` says that `G` has no subgraph isomorphic to it, induced or not. `IsStarColoring` says that the coloring is proper and that every path on four vertices has at least three colors (`StarSix/Defs.lean`).

| Paper | Statement | In Lean (`StarSix.`) |
|---|---|---|
| Theorem 1 | A finite graph without the tree has an auxiliary graph Q between G and its square, with property (a) on paths and at most five neighbors for some vertex of every nonempty set (b) | `theorem_one` |
| Corollary 2 | It has a star coloring from any lists of six colors | `corollary_two` |
| Corollary 2, sharpness | The complete graph on six vertices doesn't contain the tree and has no star coloring with five colors | `corollary_two_sharp` |

Everything the paper states as a theorem is covered. The computer check in the paper is separate, and the proof doesn't depend on it.

## Where the proof is

| File | Content |
|---|---|
| `Defs` | The tree and star colorings |
| `Nbh` | Lemma 3 and Lemma 4: neighborhoods and linked vertices |
| `Greedy` | The graph Q from the protected sets, Lemma 5, greedy coloring |
| `Local`, `Cases` | The three cases, for one component of the high vertices |
| `Main` | The components put together, and the theorems under the names `auxiliary_graph`, `star_list_coloring`, `six_sharp` |
| `Agree` | Comparison with the second translation |

The third case (a vertex of degree at least five) follows a longer argument than the one now in the paper.

## How it was checked

- All files compiled from an empty output folder: `logs/build.log`. The statements in full with their axioms: `logs/axioms.txt`. GitHub repeats the build and this comparison on every push.
- `lake comparator` accepts `Solution.lean` for the statements in `Challenge.lean`, with Lean's kernel and two further checkers, nanoda and con-ron: `logs/comparator.log`. As controls, seven altered statement files were refused, and one with a changed comment was accepted: `logs/comparator-controls.log`.

## Do the Lean statements say what the paper says?

`StarSix/Agree.lean` starts with definitions and statements that another model (Google's Gemini) wrote from the text of the results alone, without seeing these files. Below them it is proved that they follow from the theorems here (`Outside.theorem_1`, `Outside.theorem_2`). Of that text only the import line was changed, and the lines that make the file a module were added.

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
