module

public import StarSix.Defs

/-! # Neighborhoods in a graph without the tree -/

@[expose] public section

namespace StarSix
open Finset Classical
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- Neighborhood as a finite set. -/
noncomputable def nb (G : SimpleGraph V) (v : V) : Finset V := univ.filter (G.Adj v)

@[simp] lemma mem_nb {u v : V} : u ∈ nb G v ↔ G.Adj v u := by simp [nb]

/-- Degree at least three. -/
def High (G : SimpleGraph V) (v : V) : Prop := 3 ≤ (nb G v).card

lemma low_card {v : V} (h : ¬ High G v) : (nb G v).card ≤ 2 := by
  unfold High at h; omega

/-- Two disjoint pairs. -/
lemma pairs {B C : Finset V} (hB : 2 ≤ B.card) (hC : 2 ≤ C.card) (hU : 4 ≤ (B ∪ C).card) :
    ∃ b₁ ∈ B, ∃ b₂ ∈ B, ∃ c₁ ∈ C, ∃ c₂ ∈ C,
      b₁ ≠ b₂ ∧ c₁ ≠ c₂ ∧ b₁ ≠ c₁ ∧ b₁ ≠ c₂ ∧ b₂ ≠ c₁ ∧ b₂ ≠ c₂ := by
  obtain ⟨B', hB', h2, hr⟩ : ∃ B' ⊆ B, B'.card = 2 ∧ 2 ≤ (C \ B').card := by
    have e1 : (B ∪ C).card = (B \ C).card + C.card := by
      rw [← sdiff_union_self_eq_union, card_union_of_disjoint sdiff_disjoint]
    by_cases h : 2 ≤ (B \ C).card
    · obtain ⟨B', h1, h2⟩ := exists_subset_card_eq h
      refine ⟨B', h1.trans sdiff_subset, h2, ?_⟩
      have : C \ B' = C := by
        ext x; simp only [mem_sdiff, and_iff_left_iff_imp]
        intro hx hx'; exact (mem_sdiff.1 (h1 hx')).2 hx
      rwa [this]
    · obtain ⟨B', h0, h1, h2⟩ := exists_subsuperset_card_eq (sdiff_subset (s := B) (t := C))
        (n := 2) (by omega) hB
      refine ⟨B', h1, h2, ?_⟩
      have e2 : (C \ B').card + (B' ∩ C).card = C.card := by
        rw [inter_comm]; exact card_sdiff_add_card_inter C B'
      have e3 : (B' \ C).card + (B' ∩ C).card = B'.card := card_sdiff_add_card_inter B' C
      have e4 : (B \ C).card ≤ (B' \ C).card := card_le_card (by
        intro x hx; exact mem_sdiff.2 ⟨h0 hx, (mem_sdiff.1 hx).2⟩)
      omega
  obtain ⟨b₁, b₂, hb, rfl⟩ := card_eq_two.1 h2
  obtain ⟨C', hC', h2'⟩ := exists_subset_card_eq hr
  obtain ⟨c₁, c₂, hc, rfl⟩ := card_eq_two.1 h2'
  have k1 := mem_sdiff.1 (hC' (mem_insert_self c₁ {c₂}))
  have k2 := mem_sdiff.1 (hC' (mem_insert_of_mem (mem_singleton_self c₂)))
  simp only [mem_insert, mem_singleton, not_or] at k1 k2
  exact ⟨b₁, hB' (by simp), b₂, hB' (by simp), c₁, k1.1, c₂, k2.1, hb, hc,
    Ne.symm k1.2.1, Ne.symm k2.2.1, Ne.symm k1.2.2, Ne.symm k2.2.2⟩

/-- The basic restriction. -/
lemma basic (hG : tree.Free G) {u v m : V} (huv : u ≠ v) (hu : G.Adj m u) (hv : G.Adj m v)
    (hB : 2 ≤ ((nb G u).erase v |>.erase m).card) (hC : 2 ≤ ((nb G v).erase u |>.erase m).card) :
    (((nb G u).erase v |>.erase m) ∪ ((nb G v).erase u |>.erase m)).card ≤ 3 := by
  by_contra h
  obtain ⟨b₁, h1, b₂, h2, c₁, h3, c₂, h4, h12, h34, h13, h14, h23, h24⟩ :=
    pairs hB hC (by omega)
  simp only [mem_erase, mem_nb] at h1 h2 h3 h4
  obtain ⟨a1, a2, a3⟩ := h1
  obtain ⟨b1, b2, b3⟩ := h2
  obtain ⟨c1, c2, c3⟩ := h3
  obtain ⟨d1, d2, d3⟩ := h4
  apply hG
  refine ⟨⟨⟨![u, m, v, b₁, b₂, c₁, c₂], ?_⟩, ?_⟩⟩
  · intro i j hij
    simp only [tree, SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff,
      Sym2.eq_iff] at hij
    obtain ⟨hij, -⟩ := hij
    rcases hij with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
      (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
      (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    all_goals first
      | exact hu | exact hu.symm | exact hv | exact hv.symm
      | exact a3 | exact a3.symm | exact b3 | exact b3.symm
      | exact c3 | exact c3.symm | exact d3 | exact d3.symm
  · have := hu.ne; have := hv.ne; have := a3.ne; have := b3.ne; have := c3.ne; have := d3.ne
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; simp at hij; tauto)

lemma card_erase2 {s : Finset V} {a b : V} : s.card ≤ ((s.erase a).erase b).card + 2 := by
  have h1 := pred_card_le_card_erase (s := s) (a := a)
  have h2 := pred_card_le_card_erase (s := s.erase a) (a := b)
  omega

/-- Two high vertices that are not adjacent but have a common neighbor. -/
lemma nbh1 (hG : tree.Free G) {u v m : V} (huv : u ≠ v) (hn : ¬ G.Adj u v)
    (hu : G.Adj m u) (hv : G.Adj m v) (h3 : High G u) (h3' : High G v) :
    (nb G u ∪ nb G v).card ≤ 4 := by
  unfold High at h3 h3'
  have e1 : (nb G u).erase v = nb G u := erase_eq_of_notMem (by simpa using hn)
  have e2 : (nb G v).erase u = nb G v :=
    erase_eq_of_notMem (by simpa using fun h => hn h.symm)
  have c1 := card_erase_of_mem (show m ∈ nb G u by simpa using hu.symm)
  have c2 := card_erase_of_mem (show m ∈ nb G v by simpa using hv.symm)
  have := basic hG huv hu hv (by rw [e1]; omega) (by rw [e2]; omega)
  rw [e1, e2, ← erase_union_distrib] at this
  have := pred_card_le_card_erase (s := nb G u ∪ nb G v) (a := m)
  omega

lemma nbh1_deg (hG : tree.Free G) {u v m : V} (huv : u ≠ v) (hn : ¬ G.Adj u v)
    (hu : G.Adj m u) (hv : G.Adj m v) (h3 : High G u) (h3' : High G v) :
    (nb G u).card ≤ 4 :=
  (card_le_card subset_union_left).trans (nbh1 hG huv hn hu hv h3 h3')

lemma nbh1_common (hG : tree.Free G) {u v m : V} (huv : u ≠ v) (hn : ¬ G.Adj u v)
    (hu : G.Adj m u) (hv : G.Adj m v) (h3 : High G u) (h3' : High G v) :
    (nb G u).card ≤ (nb G u ∩ nb G v).card + 1 := by
  have := nbh1 hG huv hn hu hv h3 h3'
  have := card_union_add_card_inter (nb G u) (nb G v)
  unfold High at h3'
  omega

/-- Two adjacent vertices of degree at least four with a common neighbor. -/
lemma nbh2 (hG : tree.Free G) {u v m : V} (h : G.Adj u v)
    (hu : G.Adj m u) (hv : G.Adj m v) (h3 : 4 ≤ (nb G u).card) (h3' : 4 ≤ (nb G v).card) :
    ((nb G u).erase v ∪ (nb G v).erase u).card ≤ 4 := by
  have a1 := card_erase2 (s := nb G u) (a := v) (b := m)
  have a2 := card_erase2 (s := nb G v) (a := u) (b := m)
  have := basic hG h.ne hu hv (by omega) (by omega)
  rw [← erase_union_distrib] at this
  have := pred_card_le_card_erase (s := (nb G u).erase v ∪ (nb G v).erase u) (a := m)
  omega

lemma nbh2_deg (hG : tree.Free G) {u v m : V} (h : G.Adj u v)
    (hu : G.Adj m u) (hv : G.Adj m v) (h3 : 4 ≤ (nb G u).card) (h3' : 4 ≤ (nb G v).card) :
    (nb G u).card ≤ 5 := by
  have := nbh2 hG h hu hv h3 h3'
  have h1 : ((nb G u).erase v).card ≤ 4 := (card_le_card subset_union_left).trans this
  have := pred_card_le_card_erase (s := nb G u) (a := v)
  omega

/-- If moreover `u` has degree five, it sees all neighbors of `v`. -/
lemma nbh2_sub (hG : tree.Free G) {u v m : V} (h : G.Adj u v)
    (hu : G.Adj m u) (hv : G.Adj m v) (h3 : 5 ≤ (nb G u).card) (h3' : 4 ≤ (nb G v).card)
    {x : V} (hx : G.Adj v x) (hxu : x ≠ u) : G.Adj u x := by
  have := nbh2 hG h hu hv (by omega) h3'
  have e : ((nb G u).erase v) = (nb G u).erase v ∪ (nb G v).erase u := by
    apply eq_of_subset_of_card_le subset_union_left
    have := pred_card_le_card_erase (s := nb G u) (a := v)
    omega
  have : x ∈ (nb G u).erase v := by rw [e]; simp [hx, hxu]
  simpa using (mem_erase.1 this).2

/-- Linked pairs. -/
def Linked (G : SimpleGraph V) (u v : V) : Prop :=
  u ≠ v ∧ High G u ∧ High G v ∧ ¬ G.Adj u v ∧ (∃ m, G.Adj m u ∧ G.Adj m v) ∧
    ∀ m, G.Adj m u → G.Adj m v → ¬ High G m

/-- High neighbors. -/
noncomputable def hn (G : SimpleGraph V) (v : V) : Finset V := (nb G v).filter (High G)

@[simp] lemma mem_hn {u v : V} : u ∈ hn G v ↔ G.Adj v u ∧ High G u := by simp [hn]

lemma linked_common (hG : tree.Free G) {u v : V} (h : Linked G u v) :
    (nb G u).card ≤ (nb G u ∩ nb G v).card + 1 := by
  obtain ⟨h1, h2, h3, h4, ⟨m, h5, h6⟩, -⟩ := h
  exact nbh1_common hG h1 h4 h5 h6 h2 h3

lemma linked_hn (hG : tree.Free G) {u v : V} (h : Linked G u v) : (hn G u).card ≤ 1 := by
  have h0 := linked_common hG h
  have : (hn G u).card + (nb G u ∩ nb G v).card ≤ (nb G u).card := by
    rw [← card_union_of_disjoint]
    · apply card_le_card
      intro x; simp only [mem_union, mem_hn, mem_inter, mem_nb]; tauto
    · rw [disjoint_left]
      intro x hx hx'
      simp only [mem_hn, mem_inter, mem_nb] at hx hx'
      exact h.2.2.2.2.2 x hx'.1.symm hx'.2.symm hx.2
  omega

lemma three_low {l a b c : V} (ha : G.Adj l a) (hb : G.Adj l b) (hc : G.Adj l c)
    (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c) : High G l := by
  have : ({a, b, c} : Finset V) ⊆ nb G l := by
    intro x; simp only [mem_insert, mem_singleton, mem_nb]; rintro (rfl | rfl | rfl) <;> assumption
  have := card_le_card this
  rwa [card_eq_three.2 ⟨a, b, c, h1, h2, h3, rfl⟩] at this

lemma linked_unique (hG : tree.Free G) {u v v' : V} (h : Linked G u v) (h' : Linked G u v') :
    v = v' := by
  by_contra hne
  have h0 := linked_common hG h
  have h1 := linked_common hG h'
  have : (nb G u ∩ nb G v).card + (nb G u ∩ nb G v').card ≤ (nb G u).card := by
    rw [← card_union_of_disjoint]
    · apply card_le_card
      intro x; simp only [mem_union, mem_inter]; tauto
    · rw [disjoint_left]
      intro x hx hx'
      simp only [mem_inter, mem_nb] at hx hx'
      exact h.2.2.2.2.2 x hx.1.symm hx.2.symm
        (three_low hx.1.symm hx.2.symm hx'.2.symm h.1 h'.1 hne)
  have := h.2.1
  unfold High at this
  omega

end StarSix
