module

public import StarSix.Greedy

/-! # The protected neighbors in one component of the high vertices -/

@[expose] public section

namespace StarSix
open Finset Classical
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- `U` is a component of the graph on the high vertices. -/
structure IsComp (G : SimpleGraph V) (U : V → Prop) : Prop where
  high : ∀ v, U v → High G v
  closed : ∀ v u, U v → G.Adj v u → High G u → U u
  conn : ∀ W : V → Prop, (∃ v, U v ∧ W v) → (∃ v, U v ∧ ¬ W v) →
    ∃ v u, U v ∧ U u ∧ W v ∧ ¬ W u ∧ G.Adj v u
  ne : ∃ v, U v

/-- The conditions on the protected sets inside one component. -/
structure Local (G : SimpleGraph V) (P : V → V → Prop) (U : V → Prop) : Prop where
  S0 : ∀ v u, U v → P v u → G.Adj v u ∧ High G u
  S1 : ∀ u v, U u → U v → G.Adj u v → P v u ∨ P u v
  S2 : ∀ v l, U v → G.Adj v l → ¬ High G l → 3 ≤ (prot P v).card →
    4 ≤ (nb G v).card ∧ ∃ w, w ≠ v ∧ G.Adj l w ∧ 4 ≤ (nb G w).card
  S3 : ∀ W : Finset V, W.Nonempty → (∀ v ∈ W, U v) →
    ∃ v ∈ W, (W.filter (QAdj G P v)).card ≤ 5 ∧
      ((∃ t, ¬ U t ∧ Linked G v t) → (W.filter (QAdj G P v)).card ≤ 4)

/-! ## Case 1: all degrees are three -/

/-- High `Q`-neighbors. -/
noncomputable def R (G : SimpleGraph V) (P : V → V → Prop) (v : V) : Finset V :=
  univ.filter fun t => High G t ∧ QAdj G P v t

lemma R_card (hG : tree.Free G) {P : V → V → Prop} {U : V → Prop} (hU : IsComp G U)
    (h3 : ∀ v, U v → (nb G v).card = 3) {v : V} (hv : U v) :
    (R G P v).card ≤ (hn G v).card + 3 := by
  set T : Finset V := univ.filter fun t => High G t ∧ t ≠ v ∧ ¬ G.Adj v t ∧
    ∃ m, G.Adj m v ∧ G.Adj m t with hT
  have h1 : R G P v ⊆ hn G v ∪ T := by
    intro t ht
    obtain ⟨a, b, c⟩ := (mem_filter.1 ht).2
    by_cases hadj : G.Adj v t
    · exact mem_union_left _ (by simp [hadj, a])
    · rcases c with c | ⟨m, c1, c2, -⟩
      · exact absurd c hadj
      · exact mem_union_right _ (by simp [hT, a, b.symm, hadj]; exact ⟨m, c1, c2⟩)
  have h2 : T.card * 2 ≤ (nb G v).card * 2 := by
    apply card_mul_le_card_mul (fun t m => G.Adj m t)
    · intro t ht
      obtain ⟨a, b, c, m, c1, c2⟩ := (mem_filter.1 ht).2
      have := nbh1_common hG b.symm c c1 c2 (hU.high v hv) a
      rw [h3 v hv] at this
      have e : (nb G v).bipartiteAbove (fun t m => G.Adj m t) t = nb G v ∩ nb G t := by
        ext x; simp [bipartiteAbove, SimpleGraph.adj_comm]
      rw [e]; omega
    · intro m hm
      rw [mem_nb] at hm
      have e : T.bipartiteBelow (fun t m => G.Adj m t) m ⊆ (nb G m).erase v := by
        intro t; simp only [bipartiteBelow, mem_filter, hT, mem_erase, mem_nb]; tauto
      have := card_le_card e
      rw [card_erase_of_mem (by simpa using hm.symm)] at this
      have : (nb G m).card ≤ 3 := by
        by_cases Hm : High G m
        · exact (h3 m (hU.closed v m hv hm Hm)).le
        · exact (low_card Hm).trans (by norm_num)
      omega
  rw [h3 v hv] at h2
  have := (card_le_card h1).trans (card_union_le _ _)
  omega

lemma hn_card (G : SimpleGraph V) (v : V) : (hn G v).card ≤ (nb G v).card :=
  card_le_card (filter_subset _ _)

lemma case1_aux (hG : tree.Free G) {P : V → V → Prop} {U : V → Prop} (hU : IsComp G U)
    (h3 : ∀ v, U v → (nb G v).card = 3)
    (S0 : ∀ v u, U v → P v u → G.Adj v u ∧ High G u)
    (S1 : ∀ u v, U u → U v → G.Adj u v → P v u ∨ P u v)
    (h5 : ∃ v, U v ∧ (univ.filter fun t => U t ∧ QAdj G P v t).card ≤ 5) : Local G P U := by
  refine ⟨S0, S1, ?_, ?_⟩
  · intro v l hv hl hl' hp
    exfalso
    have : prot P v ⊆ (nb G v).erase l := by
      intro x hx
      obtain ⟨a, b⟩ := S0 v x hv (mem_prot.1 hx)
      refine mem_erase.2 ⟨?_, by simpa using a⟩
      rintro rfl; exact hl' b
    have := card_le_card this
    rw [card_erase_of_mem (by simpa using hl), h3 v hv] at this
    omega
  · intro W hW hWU
    have part : ∀ v ∈ W, (∃ t, ¬ U t ∧ Linked G v t) → (W.filter (QAdj G P v)).card ≤ 4 := by
      rintro v hv ⟨t, -, ht⟩
      have a1 := linked_hn hG ht
      have a2 := R_card hG (P := P) hU h3 (hWU v hv)
      have a3 : W.filter (QAdj G P v) ⊆ R G P v := by
        intro x hx
        obtain ⟨b1, b2⟩ := mem_filter.1 hx
        exact mem_filter.2 ⟨mem_univ _, hU.high x (hWU x b1), b2⟩
      have := card_le_card a3
      omega
    by_cases hall : ∀ v, U v → v ∈ W
    · obtain ⟨v, hv, hv5⟩ := h5
      refine ⟨v, hall v hv, ?_, part v (hall v hv)⟩
      refine (card_le_card ?_).trans hv5
      intro x hx
      obtain ⟨b1, b2⟩ := mem_filter.1 hx
      exact mem_filter.2 ⟨mem_univ _, hWU x b1, b2⟩
    · push Not at hall
      obtain ⟨u, hu, hu'⟩ := hall
      obtain ⟨w, hw⟩ := hW
      obtain ⟨v, u, a, b, c, d, e⟩ := hU.conn (· ∈ W) ⟨w, hWU w hw, hw⟩ ⟨u, hu, hu'⟩
      refine ⟨v, c, ?_, part v c⟩
      have a2 := R_card hG (P := P) hU h3 a
      have a3 : W.filter (QAdj G P v) ⊆ (R G P v).erase u := by
        intro x hx
        obtain ⟨b1, b2⟩ := mem_filter.1 hx
        refine mem_erase.2 ⟨fun hh => d (hh ▸ b1),
          mem_filter.2 ⟨mem_univ _, hU.high x (hWU x b1), b2⟩⟩
      have := card_le_card a3
      rw [card_erase_of_mem (show u ∈ R G P v from
        mem_filter.2 ⟨mem_univ _, hU.high u b, e.ne, Or.inl e⟩)] at this
      have := hn_card G v
      rw [h3 v a] at this
      omega

lemma case1 (hG : tree.Free G) {U : V → Prop} (hU : IsComp G U)
    (h3 : ∀ v, U v → (nb G v).card = 3) : ∃ P, Local G P U := by
  by_cases h5 : ∃ v, U v ∧
      (univ.filter fun t => U t ∧ QAdj G (fun v u => G.Adj v u ∧ High G u) v t).card ≤ 5
  · exact ⟨_, case1_aux hG hU h3 (fun v u _ h => h)
      (fun u v hu _ h => Or.inl ⟨h.symm, hU.high u hu⟩) h5⟩
  · push Not at h5
    obtain ⟨p, hp⟩ := hU.ne
    have p6 := h5 p hp
    -- some `q` is a `Q`-neighbor of `p` but not a neighbor
    obtain ⟨q, hq, hq'⟩ : ∃ q ∈ univ.filter (fun t => U t ∧
        QAdj G (fun v u => G.Adj v u ∧ High G u) p t), q ∉ nb G p := by
      apply exists_mem_notMem_of_card_lt_card
      rw [h3 p hp]; omega
    obtain ⟨hqU, hpq, -⟩ := (mem_filter.1 hq).2
    have hq0 := (mem_filter.1 hq).2.2
    rw [mem_nb] at hq'
    have allhigh : ∀ m, G.Adj p m → High G m := by
      have a1 := R_card hG (P := fun v u => G.Adj v u ∧ High G u) hU h3 hp
      have a2 : (univ.filter fun t => U t ∧
          QAdj G (fun v u => G.Adj v u ∧ High G u) p t).card ≤
          (R G (fun v u => G.Adj v u ∧ High G u) p).card := by
        apply card_le_card
        intro x hx
        obtain ⟨b1, b2⟩ := (mem_filter.1 hx).2
        exact mem_filter.2 ⟨mem_univ _, hU.high x b1, b2⟩
      have a3 : hn G p = nb G p :=
        eq_of_subset_of_card_le (filter_subset _ _) (by rw [h3 p hp]; omega)
      intro m hm
      have : m ∈ hn G p := by rw [a3]; simpa using hm
      exact (mem_hn.1 this).2
    set P : V → V → Prop := fun v u =>
      G.Adj v u ∧ High G u ∧ ¬ ((u = p ∨ u = q) ∧ G.Adj v p ∧ G.Adj v q) with hP
    refine ⟨P, case1_aux hG hU h3 (fun v u _ h => ⟨h.1, h.2.1⟩) ?_ ⟨p, hp, ?_⟩⟩
    · intro u v hu hv h
      by_cases hc : (u = p ∨ u = q) ∧ G.Adj v p ∧ G.Adj v q
      · right
        refine ⟨h, hU.high v hv, ?_⟩
        rintro ⟨rfl | rfl, -, -⟩
        · exact G.loopless.irrefl _ hc.2.1
        · exact G.loopless.irrefl _ hc.2.2
      · exact Or.inl ⟨h.symm, hU.high u hu, hc⟩
    · have a1 := R_card hG (P := fun v u => G.Adj v u ∧ High G u) hU h3 hp
      have a2 : (univ.filter fun t => U t ∧ QAdj G P p t) ⊆
          (R G (fun v u => G.Adj v u ∧ High G u) p).erase q := by
        intro x hx
        obtain ⟨b1, b2, b3⟩ := (mem_filter.1 hx).2
        refine mem_erase.2 ⟨?_, mem_filter.2 ⟨mem_univ _, hU.high x b1, b2, ?_⟩⟩
        · rintro rfl
          rcases b3 with b3 | ⟨m, c1, c2, c3⟩
          · exact hq' b3
          · have := allhigh m c1.symm
            simp only [hP] at c3
            tauto
        · rcases b3 with b3 | ⟨m, c1, c2, c3⟩
          · exact Or.inl b3
          · right; refine ⟨m, c1, c2, ?_⟩
            simp only [hP] at c3
            tauto
      have a3 := card_le_card a2
      rw [card_erase_of_mem (show q ∈ R G (fun v u => G.Adj v u ∧ High G u) p from
        mem_filter.2 ⟨mem_univ _, hU.high q hqU, hq0⟩)] at a3
      have := hn_card G p
      rw [h3 p hp] at this
      omega

end StarSix
