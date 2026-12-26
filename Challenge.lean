module

public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Data.Fintype.EquivFin

/-!
# Star coloring graphs without the smallest two-branched tree

Statements of the paper with this title (Z. Loevseth, 2026, https://hexagonmath.org/2612.08752) and all definitions that they need. `Solution.lean` proves them.

**The objects.** `tree` is the tree with seven vertices that is a path on three vertices with two further leaves at each end.
A graph `G` with `tree.Free G` has no subgraph isomorphic to it, induced or not. This is `SimpleGraph.Free` in Mathlib. A star
coloring is a proper coloring in which every path on four vertices has at least three colors.

**What is proved.** Every finite graph without the tree has a star coloring from any lists of six colors. Six is best possible:
the complete graph on six vertices does not contain the tree and has no star coloring with five colors. The first theorem gives
the auxiliary graph `Q` from which the coloring is made greedily.

**Not stated here.** The remarks of the paper on the acyclic choice number and on other trees, and its computer check.
-/

@[expose] public section

namespace StarSix

/-- The tree with seven vertices: the path `0 - 1 - 2` with two further leaves `3, 4` at `0` and `5, 6` at `2`. -/
def tree : SimpleGraph (Fin 7) :=
  SimpleGraph.fromEdgeSet {s(0, 1), s(1, 2), s(0, 3), s(0, 4), s(2, 5), s(2, 6)}

/-- A star coloring: a proper coloring in which every path on four distinct vertices
receives at least three colors. -/
def IsStarColoring {V C : Type*} [DecidableEq C] (G : SimpleGraph V) (φ : V → C) : Prop :=
  (∀ u v, G.Adj u v → φ u ≠ φ v) ∧
  ∀ x y z w, G.Adj x y → G.Adj y z → G.Adj z w → x ≠ z → x ≠ w → y ≠ w →
    3 ≤ ({φ x, φ y, φ z, φ w} : Finset C).card

open Classical in
/-- **Theorem 1.** For every finite graph `G` without the tree there is a graph `Q` on the same vertices that contains `G` and
joins only vertices at distance one or two in `G`, such that (a) for every path `x y z w` in `G`, `x z` or `y w` is an edge of
`Q`, and (b) every nonempty set `W` of vertices contains a vertex with at most five `Q`-neighbors in `W`. -/
theorem theorem_one {V : Type*} [Finite V] (G : SimpleGraph V) (hG : tree.Free G) :
    ∃ Q : SimpleGraph V, G ≤ Q ∧
      (∀ u v, Q.Adj u v → G.Adj u v ∨ ∃ m, G.Adj u m ∧ G.Adj m v) ∧
      (∀ x y z w, G.Adj x y → G.Adj y z → G.Adj z w → x ≠ z → x ≠ w → y ≠ w →
        Q.Adj x z ∨ Q.Adj y w) ∧
      ∀ W : Finset V, W.Nonempty → ∃ v ∈ W, (W.filter fun u => Q.Adj v u).card ≤ 5 := by
  sorry

/-- **Corollary 2, the bound.** A finite graph without the tree has a star coloring from any lists of at least six colors. -/
theorem corollary_two {V C : Type*} [Finite V] [DecidableEq C] (G : SimpleGraph V) (hG : tree.Free G)
    (L : V → Finset C) (hL : ∀ v, 6 ≤ (L v).card) :
    ∃ φ : V → C, (∀ v, φ v ∈ L v) ∧ IsStarColoring G φ := by
  sorry

/-- **Corollary 2, six is best possible.** The complete graph on six vertices does not contain the tree and has no star coloring
with five colors. -/
theorem corollary_two_sharp : tree.Free (⊤ : SimpleGraph (Fin 6)) ∧
    ¬ ∃ φ : Fin 6 → Fin 5, IsStarColoring (⊤ : SimpleGraph (Fin 6)) φ := by
  sorry

end StarSix
