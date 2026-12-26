import StarSix.Cases

/-! # The main theorem -/

namespace StarSix
open Finset Classical
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- The graph on the high vertices. -/
def GH (G : SimpleGraph V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ High G u ∧ High G v
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩

/-- The component of a high vertex. -/
def comp (G : SimpleGraph V) (c : (GH G).ConnectedComponent) (v : V) : Prop :=
  High G v ∧ (GH G).connectedComponentMk v = c

lemma isComp {v : V} (hv : High G v) : IsComp G (comp G ((GH G).connectedComponentMk v)) := by
  refine ⟨fun u h => h.1, ?_, ?_, ⟨v, hv, rfl⟩⟩
  · rintro u w ⟨h1, h2⟩ h3 h4
    refine ⟨h4, ?_⟩
    rw [← h2]
    exact (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
      (show (GH G).Adj u w from ⟨h3, h1, h4⟩)).symm
  · rintro W ⟨a, ⟨a1, a2⟩, a3⟩ ⟨b, ⟨b1, b2⟩, b3⟩
    have hr : (GH G).Reachable a b := SimpleGraph.ConnectedComponent.exact (a2.trans b2.symm)
    obtain ⟨p⟩ := hr
    clear b2
    induction p with
    | nil => exact absurd a3 b3
    | @cons a c b h p ih =>
      have hc : (GH G).connectedComponentMk c = (GH G).connectedComponentMk v := by
        rw [← a2]
        exact (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj h).symm
      by_cases h1 : W c
      · have hcH := h.2.2
        apply ih <;> assumption
      · exact ⟨a, c, ⟨a1, a2⟩, ⟨h.2.2, hc⟩, a3, h1, h.1⟩

/-- Every component has suitable protected sets. -/
lemma local_exists (hG : tree.Free G) {U : V → Prop} (hU : IsComp G U) : ∃ P, Local G P U := by
  by_cases h5 : ∃ s, U s ∧ 5 ≤ (nb G s).card
  · obtain ⟨s, hs, h⟩ := h5
    exact case3 hG hU hs h
  by_cases h4 : ∃ s, U s ∧ (nb G s).card = 4
  · obtain ⟨s, hs, h⟩ := h4
    exact case2 hG hU hs h
  push Not at h5 h4
  apply case1 hG hU
  intro v hv
  have h1 := hU.high v hv
  have h2 := h5 v hv
  have h3 := h4 v hv
  unfold High at h1
  omega

/-- Suitable protected sets exist. -/
lemma good_exists (hG : tree.Free G) : ∃ P, Good G P := by
  have H : ∀ v, High G v → ∃ P, Local G P (comp G ((GH G).connectedComponentMk v)) :=
    fun v hv => local_exists hG (isComp hv)
  have H' : ∀ c : (GH G).ConnectedComponent, ∃ P, (∃ v, comp G c v) → Local G P (comp G c) := by
    intro c
    by_cases h : ∃ v, comp G c v
    · obtain ⟨v, h1, h2⟩ := h
      obtain ⟨P, hP⟩ := H v h1
      exact ⟨P, fun _ => h2 ▸ hP⟩
    · exact ⟨fun _ _ => False, fun h' => absurd h' h⟩
  choose F hF using H'
  let cc : V → (GH G).ConnectedComponent := (GH G).connectedComponentMk
  have L : ∀ v, High G v → Local G (F (cc v)) (comp G (cc v)) := fun v hv =>
    hF _ ⟨v, hv, rfl⟩
  have same : ∀ u v, G.Adj u v → High G u → High G v → cc u = cc v := fun u v h h1 h2 =>
    SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
      (show (GH G).Adj u v from ⟨h, h1, h2⟩)
  set P : V → V → Prop := fun v u => High G v ∧ F (cc v) v u with hP
  have protP : ∀ v, High G v → prot P v = prot (F (cc v)) v := by
    intro v hv; ext u; simp [mem_prot, hP, hv]
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · rintro v u ⟨h1, h2⟩
    exact (L v h1).S0 v u ⟨h1, rfl⟩ h2
  · intro u v hu hv h
    have e := same u v h hu hv
    rcases (L v hv).S1 u v ⟨hu, e⟩ ⟨hv, rfl⟩ h with h1 | h1
    · exact Or.inl ⟨hv, h1⟩
    · exact Or.inr ⟨hu, by rw [e]; exact h1⟩
  · intro v l hl hl' hp
    by_cases hv : High G v
    · rw [protP v hv] at hp
      exact (L v hv).S2 v l ⟨hv, rfl⟩ hl hl' hp
    · have : prot P v = ∅ := by ext u; simp [mem_prot, hP, hv]
      rw [this] at hp; simp at hp
  · intro W ⟨w, hw⟩ hWH
    have hwH := hWH w hw
    set W' := W.filter fun v => cc v = cc w with hW'
    obtain ⟨v, hv, h1, h2⟩ := (L w hwH).S3 W' ⟨w, by simp [hW', hw]⟩ (by
      intro v hv
      have := mem_filter.1 hv
      exact ⟨hWH v this.1, this.2⟩)
    obtain ⟨vW, vc⟩ := mem_filter.1 hv
    have vH := hWH v vW
    refine ⟨v, vW, ?_⟩
    -- a `Q`-neighbor in the same component is one for the sets chosen there,
    -- any other one is linked to `v`
    have key : ∀ t ∈ W, QAdj G P v t →
        (t ∈ W' ∧ QAdj G (F (cc w)) v t) ∨ (cc t ≠ cc w ∧ Linked G v t) := by
      rintro t ht ⟨a, b⟩
      have tH := hWH t ht
      by_cases e : cc t = cc w
      · left
        refine ⟨mem_filter.2 ⟨ht, e⟩, a, ?_⟩
        rcases b with b | ⟨m, b1, b2, b3⟩
        · exact Or.inl b
        · refine Or.inr ⟨m, b1, b2, ?_⟩
          by_cases mH : High G m
          · have em : cc m = cc w := (same m v b1 mH vH).trans vc
            simp only [hP, em] at b3
            tauto
          · exact Or.inl mH
      · right
        refine ⟨e, a, vH, tH, ?_, ?_, ?_⟩
        · intro h; exact e ((same v t h vH tH).symm.trans vc)
        · rcases b with b | ⟨m, b1, b2, -⟩
          · exact absurd ((same v t b vH tH).symm.trans vc) e
          · exact ⟨m, b1, b2⟩
        · intro m m1 m2 mH
          exact e ((same m t m2 mH tH).symm.trans ((same m v m1 mH vH).trans vc))
    by_cases hl : ∃ t, cc t ≠ cc w ∧ Linked G v t
    · obtain ⟨t, t1, t2⟩ := hl
      have h4 := h2 ⟨t, fun h => t1 h.2, t2⟩
      have : W.filter (QAdj G P v) ⊆ insert t (W'.filter (QAdj G (F (cc w)) v)) := by
        intro x hx
        obtain ⟨x1, x2⟩ := mem_filter.1 hx
        rcases key x x1 x2 with h | h
        · exact mem_insert_of_mem (mem_filter.2 h)
        · rw [linked_unique hG h.2 t2]; exact mem_insert_self _ _
      have := (card_le_card this).trans (card_insert_le _ _)
      omega
    · refine (card_le_card ?_).trans h1
      intro x hx
      obtain ⟨x1, x2⟩ := mem_filter.1 hx
      rcases key x x1 x2 with h | h
      · exact mem_filter.2 h
      · exact absurd ⟨x, h⟩ hl

/-- **Theorem 1.** A finite graph `G` without the seven-vertex tree has an auxiliary graph `Q`
with `G ⊆ Q ⊆ G²` such that (a) on every path `x y z w` one of the pairs `x z`, `y w` is an edge
of `Q`, and (b) every nonempty set `W` of vertices has a member with at most five `Q`-neighbors
in `W`. -/
theorem auxiliary_graph (hG : tree.Free G) :
    ∃ Q : SimpleGraph V, G ≤ Q ∧
      (∀ u v, Q.Adj u v → G.Adj u v ∨ ∃ m, G.Adj u m ∧ G.Adj m v) ∧
      (∀ x y z w, G.Adj x y → G.Adj y z → G.Adj z w → x ≠ z → x ≠ w → y ≠ w →
        Q.Adj x z ∨ Q.Adj y w) ∧
      ∀ W : Finset V, W.Nonempty → ∃ v ∈ W, (W.filter (Q.Adj v)).card ≤ 5 := by
  obtain ⟨P, hP⟩ := good_exists hG
  refine ⟨⟨QAdj G P, ⟨fun _ _ h => h.symm⟩, ⟨fun _ h => h.1 rfl⟩⟩, ?_, ?_, ?_, ?_⟩
  · intro u v h
    exact ⟨h.ne, Or.inl h⟩
  · rintro u v ⟨-, h | ⟨m, h1, h2, -⟩⟩
    · exact Or.inl h
    · exact Or.inr ⟨m, h1.symm, h2⟩
  · intro x y z w h1 h2 h3 h4 _ h5
    exact hP.path h1 h2 h3 h4 h5
  · intro W hW
    obtain ⟨v, hv, h⟩ := hP.degenerate hG W hW
    exact ⟨v, hv, by convert h⟩

lemma three_colors {C : Type*} [DecidableEq C] {a b c d : C} (h1 : a ≠ b) (h2 : b ≠ c)
    (h3 : c ≠ d) (h : a ≠ c ∨ b ≠ d) : 3 ≤ ({a, b, c, d} : Finset C).card := by
  rcases h with h | h
  · have : ({a, b, c} : Finset C) ⊆ {a, b, c, d} := by
      intro x; simp only [mem_insert, mem_singleton]; tauto
    have h' := card_le_card this
    rwa [card_eq_three.2 ⟨a, b, c, h1, h, h2, rfl⟩] at h'
  · have : ({b, c, d} : Finset C) ⊆ {a, b, c, d} := by
      intro x; simp only [mem_insert, mem_singleton]; tauto
    have h' := card_le_card this
    rwa [card_eq_three.2 ⟨b, c, d, h2, h, h3, rfl⟩] at h'

/-- **Corollary 2.** A finite graph without the seven-vertex tree has a star coloring from any
lists of six colors. -/
theorem star_list_coloring {C : Type*} [DecidableEq C] (hG : tree.Free G) (L : V → Finset C)
    (hL : ∀ v, 6 ≤ (L v).card) : ∃ φ : V → C, (∀ v, φ v ∈ L v) ∧ IsStarColoring G φ := by
  obtain ⟨Q, h1, -, h3, h4⟩ := auxiliary_graph hG
  obtain ⟨φ, f1, f2⟩ := greedy (Q := Q.Adj) (fun _ _ h => h.symm) (fun v h => h.ne rfl)
    (fun W hW => by obtain ⟨v, hv, h⟩ := h4 W hW; exact ⟨v, hv, by convert h⟩) L hL
  refine ⟨φ, f1, fun u v h => f2 u v (h1 h), ?_⟩
  intro x y z w a b c d e f
  apply three_colors (f2 x y (h1 a)) (f2 y z (h1 b)) (f2 z w (h1 c))
  rcases h3 x y z w a b c d e f with h | h
  · exact Or.inl (f2 x z h)
  · exact Or.inr (f2 y w h)

/-- The number six is best possible: the complete graph on six vertices does not contain
the tree and has no star coloring with five colors. -/
theorem six_sharp : tree.Free (⊤ : SimpleGraph (Fin 6)) ∧
    ¬ ∃ φ : Fin 6 → Fin 5, IsStarColoring (⊤ : SimpleGraph (Fin 6)) φ := by
  constructor
  · rintro ⟨f⟩
    have := Fintype.card_le_of_injective f f.injective
    simp at this
  · rintro ⟨φ, h, -⟩
    have : Function.Injective φ := by
      intro a b hab
      by_contra hne
      exact h a b (by simpa using hne) hab
    have := Fintype.card_le_of_injective φ this
    simp at this

end StarSix

#print axioms StarSix.auxiliary_graph
#print axioms StarSix.star_list_coloring
#print axioms StarSix.six_sharp
