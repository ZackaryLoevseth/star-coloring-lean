module

public import StarSix.Nbh

/-! # The auxiliary graph and the greedy coloring -/

@[expose] public section

namespace StarSix
open Finset Classical
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- Adjacency in the auxiliary graph `Q`. `P m x` means that `x` is protected at `m`. -/
def QAdj (G : SimpleGraph V) (P : V → V → Prop) (x z : V) : Prop :=
  x ≠ z ∧ (G.Adj x z ∨ ∃ m, G.Adj m x ∧ G.Adj m z ∧ (¬ High G m ∨ P m x ∨ P m z))

lemma QAdj.symm {P : V → V → Prop} {x z : V} (h : QAdj G P x z) : QAdj G P z x := by
  obtain ⟨h1, h2 | ⟨m, a, b, c⟩⟩ := h
  · exact ⟨h1.symm, Or.inl h2.symm⟩
  · exact ⟨h1.symm, Or.inr ⟨m, b, a, by tauto⟩⟩

/-- The protected neighbors of `v`. -/
noncomputable def prot (P : V → V → Prop) (v : V) : Finset V := univ.filter (P v)

@[simp] lemma mem_prot {P : V → V → Prop} {u v : V} : u ∈ prot P v ↔ P v u := by simp [prot]

/-- The conditions on the protected sets. -/
structure Good (G : SimpleGraph V) (P : V → V → Prop) : Prop where
  S0 : ∀ v u, P v u → G.Adj v u ∧ High G u
  S1 : ∀ u v, High G u → High G v → G.Adj u v → P v u ∨ P u v
  S2 : ∀ v l, G.Adj v l → ¬ High G l → 3 ≤ (prot P v).card →
    4 ≤ (nb G v).card ∧ ∃ w, w ≠ v ∧ G.Adj l w ∧ 4 ≤ (nb G w).card
  S3 : ∀ W : Finset V, W.Nonempty → (∀ v ∈ W, High G v) →
    ∃ v ∈ W, (W.filter (QAdj G P v)).card ≤ 5

/-- Property (a) of the theorem. -/
lemma Good.path {P : V → V → Prop} (h : Good G P) {x y z w : V} (h1 : G.Adj x y)
    (h2 : G.Adj y z) (h3 : G.Adj z w) (hxz : x ≠ z) (hyw : y ≠ w) :
    QAdj G P x z ∨ QAdj G P y w := by
  by_cases hy : High G y
  · by_cases hz : High G z
    · rcases h.S1 y z hy hz h2 with h4 | h4
      · exact Or.inr ⟨hyw, Or.inr ⟨z, h2.symm, h3, by tauto⟩⟩
      · exact Or.inl ⟨hxz, Or.inr ⟨y, h1.symm, h2, by tauto⟩⟩
    · exact Or.inr ⟨hyw, Or.inr ⟨z, h2.symm, h3, by tauto⟩⟩
  · exact Or.inl ⟨hxz, Or.inr ⟨y, h1.symm, h2, by tauto⟩⟩

/-- What a low vertex `l` sees in `Q` through its neighbor `m`. -/
noncomputable def via (G : SimpleGraph V) (P : V → V → Prop) (l m : V) : Finset V :=
  univ.filter fun z => z ≠ l ∧ G.Adj m z ∧ (¬ High G m ∨ P m z)

lemma low_sub {P : V → V → Prop} (h : Good G P) {l : V} (hl : ¬ High G l) :
    univ.filter (QAdj G P l) ⊆ nb G l ∪ (nb G l).biUnion (via G P l) := by
  intro z hz
  obtain ⟨h1, h2 | ⟨m, a, b, c⟩⟩ := (mem_filter.1 hz).2
  · exact mem_union_left _ (by simpa using h2)
  · refine mem_union_right _ (mem_biUnion.2 ⟨m, by simpa using a.symm, ?_⟩)
    have : ¬ P m l := fun hh => hl (h.S0 _ _ hh).2
    simp only [via, mem_filter, mem_univ, true_and]
    exact ⟨h1.symm, b, by tauto⟩

lemma via_low {P : V → V → Prop} {l m : V} (hm : ¬ High G m) (h : G.Adj l m) :
    (via G P l m).card ≤ 1 := by
  have h1 : via G P l m ⊆ (nb G m).erase l := by
    intro z; simp only [via, mem_filter, mem_univ, true_and, mem_erase, mem_nb]; tauto
  have h2 := card_le_card h1
  rw [card_erase_of_mem (by simpa using h.symm)] at h2
  have := low_card hm
  omega

lemma via_high {P : V → V → Prop} {l m : V} (hm : High G m) : via G P l m ⊆ prot P m := by
  intro z; simp only [via, mem_filter, mem_univ, true_and, mem_prot]; tauto

lemma low_five (hG : tree.Free G) {P : V → V → Prop} (h : Good G P) {l : V}
    (hl : ¬ High G l) : (univ.filter (QAdj G P l)).card ≤ 5 := by
  have hc := low_card hl
  have hs := low_sub h hl
  by_cases h2 : ∃ x y, x ≠ y ∧ G.Adj l x ∧ G.Adj l y ∧ High G x ∧ High G y
  · obtain ⟨x, y, hxy, hx, hy, Hx, Hy⟩ := h2
    have hN : nb G l = {x, y} := by
      symm; apply eq_of_subset_of_card_le
      · intro z; simp only [mem_insert, mem_singleton, mem_nb]; rintro (rfl | rfl) <;> assumption
      · rw [card_pair hxy]; exact hc
    have hs' : univ.filter (QAdj G P l) ⊆ {x, y} ∪ (prot P x ∪ prot P y) := by
      refine hs.trans ?_
      rw [hN, biUnion_insert, singleton_biUnion]
      exact union_subset_union_right (union_subset_union (via_high Hx) (via_high Hy))
    have hlx : l ∉ prot P x := fun hh => hl (h.S0 _ _ (mem_prot.1 hh)).2
    have hly : l ∉ prot P y := fun hh => hl (h.S0 _ _ (mem_prot.1 hh)).2
    -- the bound when the common neighborhood is small
    have small : ((nb G x).erase y ∪ (nb G y).erase x).card ≤ 4 →
        (univ.filter (QAdj G P l)).card ≤ 5 := by
      intro h4
      have a1 : univ.filter (QAdj G P l) ⊆
          {x, y} ∪ ((nb G x).erase y ∪ (nb G y).erase x).erase l := by
        intro z hz
        have := hs' hz
        have zl : z ≠ l := ((mem_filter.1 hz).2.1).symm
        simp only [mem_union, mem_insert, mem_singleton, mem_prot, mem_erase, mem_nb] at this ⊢
        have b1 := h.S0 x z
        have b2 := h.S0 y z
        by_cases zx : z = x
        · tauto
        by_cases zy : z = y
        · tauto
        tauto
      have a2 := (card_le_card a1).trans (card_union_le _ _)
      rw [card_pair hxy, card_erase_of_mem (by simp [hx.symm, hy.ne])] at a2
      omega
    by_cases hadj : G.Adj x y
    · by_cases h4 : 4 ≤ (nb G x).card ∧ 4 ≤ (nb G y).card
      · exact small (nbh2 hG hadj hx hy h4.1 h4.2)
      · have p1 : (prot P x).card ≤ 2 := by
          by_contra hh
          obtain ⟨q1, w, q2, q3, q4⟩ := h.S2 x l hx.symm hl (by omega)
          have : w ∈ nb G l := by simpa using q3
          rw [hN] at this
          simp only [mem_insert, mem_singleton] at this
          rcases this with rfl | rfl
          · exact q2 rfl
          · exact h4 ⟨q1, q4⟩
        have p2 : (prot P y).card ≤ 2 := by
          by_contra hh
          obtain ⟨q1, w, q2, q3, q4⟩ := h.S2 y l hy.symm hl (by omega)
          have : w ∈ nb G l := by simpa using q3
          rw [hN] at this
          simp only [mem_insert, mem_singleton] at this
          rcases this with rfl | rfl
          · exact h4 ⟨q4, q1⟩
          · exact q2 rfl
        have p3 : ({x, y} ∩ (prot P x ∪ prot P y)).Nonempty := by
          rcases h.S1 x y Hx Hy hadj with q | q
          · exact ⟨x, by simp [q]⟩
          · exact ⟨y, by simp [q]⟩
        have p4 := card_union_add_card_inter {x, y} (prot P x ∪ prot P y)
        have p5 := card_union_le (prot P x) (prot P y)
        have p6 := card_le_card hs'
        have p7 := card_pos.2 p3
        rw [card_pair hxy] at p4
        omega
    · apply small
      exact (card_le_card (union_subset_union (erase_subset _ _) (erase_subset _ _))).trans
        (nbh1 hG hxy hadj hx hy Hx Hy)
  · have key : ∀ m ∈ nb G l, (via G P l m).card ≤ 2 := by
      intro m hm
      rw [mem_nb] at hm
      by_cases Hm : High G m
      · refine (card_le_card (via_high Hm)).trans ?_
        by_contra hh
        obtain ⟨-, w, q2, q3, q4⟩ := h.S2 m l hm.symm hl (by omega)
        exact h2 ⟨m, w, q2.symm, hm, q3, Hm, by unfold High; omega⟩
      · exact (via_low Hm hm).trans (by norm_num)
    have hs2 := (card_le_card hs).trans (card_union_le _ _)
    obtain h0 | h1 | h3 : (nb G l).card = 0 ∨ (nb G l).card = 1 ∨ (nb G l).card = 2 := by omega
    · rw [card_eq_zero.1 h0] at hs2; simp at hs2; simp [hs2]
    · obtain ⟨x, hx⟩ := card_eq_one.1 h1
      have := key x (by simp [hx])
      rw [hx, singleton_biUnion, card_singleton] at hs2
      omega
    · obtain ⟨x, y, hxy, hN⟩ := card_eq_two.1 h3
      have kx := key x (by simp [hN])
      have ky := key y (by simp [hN])
      have ax : G.Adj l x := by rw [← mem_nb, hN]; simp
      have ay : G.Adj l y := by rw [← mem_nb, hN]; simp
      have : (via G P l x).card ≤ 1 ∨ (via G P l y).card ≤ 1 := by
        by_cases Hx : High G x
        · right; exact via_low (fun Hy => h2 ⟨x, y, hxy, ax, ay, Hx, Hy⟩) ay
        · left; exact via_low Hx ax
      rw [hN, biUnion_insert, singleton_biUnion, card_pair hxy] at hs2
      have := card_union_le (via G P l x) (via G P l y)
      omega

/-- Property (b) of the theorem. -/
lemma Good.degenerate (hG : tree.Free G) {P : V → V → Prop} (h : Good G P) (W : Finset V)
    (hW : W.Nonempty) : ∃ v ∈ W, (W.filter (QAdj G P v)).card ≤ 5 := by
  by_cases hh : ∀ v ∈ W, High G v
  · exact h.S3 W hW hh
  · push Not at hh
    obtain ⟨l, hl, hl'⟩ := hh
    exact ⟨l, hl, (card_le_card (filter_subset_filter _ (subset_univ _))).trans (low_five hG h hl')⟩

/-- Greedy coloring from lists of six colors. -/
lemma greedy {C : Type*} {Q : V → V → Prop} (hs : ∀ u v, Q u v → Q v u) (hi : ∀ v, ¬ Q v v)
    (hQ : ∀ W : Finset V, W.Nonempty → ∃ v ∈ W, (W.filter (Q v)).card ≤ 5)
    (L : V → Finset C) (hL : ∀ v, 6 ≤ (L v).card) :
    ∃ φ : V → C, (∀ v, φ v ∈ L v) ∧ ∀ u v, Q u v → φ u ≠ φ v := by
  suffices H : ∀ n, ∀ W : Finset V, W.card = n → ∃ φ : V → C, (∀ v, φ v ∈ L v) ∧
      ∀ u ∈ W, ∀ v ∈ W, Q u v → φ u ≠ φ v by
    obtain ⟨φ, h1, h2⟩ := H _ univ rfl
    exact ⟨φ, h1, fun u v => h2 u (mem_univ _) v (mem_univ _)⟩
  intro n
  induction n with
  | zero =>
    intro W hW
    have : ∀ v, ∃ c, c ∈ L v := fun v => card_pos.1 (by have := hL v; omega)
    choose φ hφ using this
    refine ⟨φ, hφ, ?_⟩
    rw [card_eq_zero.1 hW]; simp
  | succ n ih =>
    intro W hW
    obtain ⟨v, hv, h5⟩ := hQ W (card_pos.1 (by omega))
    obtain ⟨φ, h1, h2⟩ := ih (W.erase v) (by rw [card_erase_of_mem hv]; omega)
    obtain ⟨c, hc, hc'⟩ : ∃ c ∈ L v, c ∉ (W.filter (Q v)).image φ := by
      apply exists_mem_notMem_of_card_lt_card
      have := hL v
      have := card_image_le (s := W.filter (Q v)) (f := φ)
      omega
    simp only [mem_image, mem_filter, not_exists, not_and, and_imp] at hc'
    refine ⟨Function.update φ v c, ?_, ?_⟩
    · intro u
      by_cases huv : u = v
      · subst huv; simpa using hc
      · simpa [huv] using h1 u
    · intro a ha b hb hab
      by_cases hav : a = v
      · subst hav
        have hba : b ≠ a := by rintro rfl; exact hi _ hab
        simp only [Function.update_self, ne_eq, hba, not_false_eq_true, Function.update_of_ne]
        exact fun e => hc' b hb hab e.symm
      · by_cases hbv : b = v
        · subst hbv
          simp only [Function.update_self, ne_eq, hav, not_false_eq_true, Function.update_of_ne]
          exact hc' a ha (hs _ _ hab)
        · simp only [ne_eq, hav, hbv, not_false_eq_true, Function.update_of_ne]
          exact h2 a (mem_erase.2 ⟨hav, ha⟩) b (mem_erase.2 ⟨hbv, hb⟩) hab

end StarSix
