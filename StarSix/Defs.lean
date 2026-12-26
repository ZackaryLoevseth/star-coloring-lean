import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

/-!
# Star coloring from lists of six colors: definitions

`tree` is the tree with seven vertices: the path `0 - 1 - 2` with two further leaves
`3, 4` at `0` and `5, 6` at `2`.
-/

namespace StarSix

/-- The seven-vertex tree. -/
def tree : SimpleGraph (Fin 7) :=
  SimpleGraph.fromEdgeSet {s(0, 1), s(1, 2), s(0, 3), s(0, 4), s(2, 5), s(2, 6)}

/-- A star coloring: a proper coloring in which every path on four distinct vertices
receives at least three colors. -/
def IsStarColoring {V C : Type*} [DecidableEq C] (G : SimpleGraph V) (φ : V → C) : Prop :=
  (∀ u v, G.Adj u v → φ u ≠ φ v) ∧
  ∀ x y z w, G.Adj x y → G.Adj y z → G.Adj z w → x ≠ z → x ≠ w → y ≠ w →
    3 ≤ ({φ x, φ y, φ z, φ w} : Finset C).card

end StarSix
