module

public import StarSix

/-! The proofs of the statements in `Challenge.lean`. The statements are the same, the proofs come from the library `StarSix`. -/

@[expose] public section

namespace StarSix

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
  have := Fintype.ofFinite V
  exact auxiliary_graph hG

/-- **Corollary 2, the bound.** A finite graph without the tree has a star coloring from any lists of at least six colors. -/
theorem corollary_two {V C : Type*} [Finite V] [DecidableEq C] (G : SimpleGraph V) (hG : tree.Free G)
    (L : V → Finset C) (hL : ∀ v, 6 ≤ (L v).card) :
    ∃ φ : V → C, (∀ v, φ v ∈ L v) ∧ IsStarColoring G φ := by
  have := Fintype.ofFinite V
  exact star_list_coloring hG L hL

/-- **Corollary 2, six is best possible.** The complete graph on six vertices does not contain the tree and has no star coloring
with five colors. -/
theorem corollary_two_sharp : tree.Free (⊤ : SimpleGraph (Fin 6)) ∧
    ¬ ∃ φ : Fin 6 → Fin 5, IsStarColoring (⊤ : SimpleGraph (Fin 6)) φ :=
  six_sharp

end StarSix
