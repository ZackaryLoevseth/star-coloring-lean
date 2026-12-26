module

public import StarSix.Local

/-! # Components with a vertex of degree four, or of degree at least five -/

@[expose] public section

namespace StarSix
open Finset Classical
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-! ## Case 2: the largest degree is four -/

lemma case2 (hG : tree.Free G) {U : V → Prop} (hU : IsComp G U) {s : V} (hs : U s)
    (h4 : (nb G s).card = 4) : ∃ P, Local G P U := by
  have Hs := hU.high s hs
  -- every other vertex of the component has all its neighbors among those of `s`
  have dist : ∀ v, U v → v = s ∨ G.Adj s v ∨ nb G v ⊆ nb G s := by
    by_contra hh
    push Not at hh
    obtain ⟨v0, hv0, n1, n2, n3⟩ := hh
    obtain ⟨v, u, a, b, c, d, e⟩ := hU.conn
      (fun v => v = s ∨ G.Adj s v ∨ nb G v ⊆ nb G s) ⟨s, hs, Or.inl rfl⟩
      ⟨v0, hv0, by tauto⟩
    push Not at d
    obtain ⟨d1, d2, d3⟩ := d
    rcases c with rfl | c | c
    · exact d2 e
    · apply d3
      have h1 := nbh1 hG d1 (fun h => d2 h.symm) e c.symm (hU.high u b) Hs
      have h2 : nb G s = nb G u ∪ nb G s :=
        eq_of_subset_of_card_le subset_union_right (by rw [h4]; exact h1)
      rw [h2]; exact subset_union_left
    · exact d2 (by simpa using c (show u ∈ nb G v by simpa using e))
  set D : Finset V := insert s (hn G s) with hD
  have hDcard : D.card ≤ 5 := by
    have h1 : D.card ≤ (hn G s).card + 1 := card_insert_le _ _
    have := hn_card G s
    omega
  have sD : s ∈ D := mem_insert_self _ _
  have inD : ∀ v, High G v → G.Adj s v → v ∈ D := fun v h1 h2 =>
    mem_insert_of_mem (mem_hn.2 ⟨h2, h1⟩)
  have Y : ∀ v, U v → v ∉ D → nb G v ⊆ nb G s := by
    intro v hv hvD
    rcases dist v hv with rfl | h | h
    · exact absurd sD hvD
    · exact absurd (inD v (hU.high v hv) h) hvD
    · exact h
  obtain ⟨r, r5, rinj⟩ : ∃ r : V → ℕ, (∀ v, r v < 5) ∧ Set.InjOn r D := by
    refine ⟨fun v => if h : v ∈ D then (D.equivFin ⟨v, h⟩).val else 0, ?_, ?_⟩
    · intro v; dsimp only; split
      · exact lt_of_lt_of_le (Fin.isLt _) hDcard
      · norm_num
    · intro a ha b hb hab
      have ha' : a ∈ D := ha
      have hb' : b ∈ D := hb
      simp only [ha', hb', dite_true] at hab
      have := D.equivFin.injective (Fin.ext hab)
      exact congrArg Subtype.val this
  set P : V → V → Prop := fun v u => G.Adj v u ∧ High G u ∧
    (v ∈ D → u ∈ D ∧ ((r u + 5 - r v) % 5 = 1 ∨ (r u + 5 - r v) % 5 = 2)) with hP
  refine ⟨P, ⟨fun v u _ h => ⟨h.1, h.2.1⟩, ?_, ?_, ?_⟩⟩
  · -- (S1)
    intro u v hu hv h
    by_cases uD : u ∈ D
    · by_cases vD : v ∈ D
      · have hne : r u ≠ r v := fun e => h.ne (rinj uD vD e)
        have a1 := r5 u
        have a2 := r5 v
        have : ((r u + 5 - r v) % 5 = 1 ∨ (r u + 5 - r v) % 5 = 2) ∨
            ((r v + 5 - r u) % 5 = 1 ∨ (r v + 5 - r u) % 5 = 2) := by omega
        rcases this with t | t
        · exact Or.inl ⟨h.symm, hU.high u hu, fun _ => ⟨uD, t⟩⟩
        · exact Or.inr ⟨h, hU.high v hv, fun _ => ⟨vD, t⟩⟩
      · exact Or.inl ⟨h.symm, hU.high u hu, fun hh => absurd hh vD⟩
    · exact Or.inr ⟨h, hU.high v hv, fun hh => absurd hh uD⟩
  · -- (S2)
    intro v l hv hl hl' hp
    by_cases vD : v ∈ D
    · exfalso
      have : (prot P v).card ≤ ({(r v + 1) % 5, (r v + 2) % 5} : Finset ℕ).card := by
        apply card_le_card_of_injOn r
        · intro u hu
          have hu' := (mem_prot.1 hu).2.2 vD
          have a1 := r5 u
          have a2 := r5 v
          simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
          omega
        · intro a ha b hb hab
          exact rinj ((mem_prot.1 ha).2.2 vD).1 ((mem_prot.1 hb).2.2 vD).1 hab
      have := this.trans card_le_two
      omega
    · have hsub := Y v hv vD
      have h1 : prot P v ⊆ (nb G v).erase l := by
        intro x hx
        have := mem_prot.1 hx
        refine mem_erase.2 ⟨?_, by simpa using this.1⟩
        rintro rfl; exact hl' this.2.1
      have := card_le_card h1
      rw [card_erase_of_mem (by simpa using hl)] at this
      refine ⟨by omega, s, fun e => vD (e ▸ sD), ?_, h4.ge⟩
      have : l ∈ nb G s := hsub (by simpa using hl)
      exact (mem_nb.1 this).symm
  · -- (S3)
    intro W hW hWU
    by_cases hY : ∃ y ∈ W, y ∉ D
    · obtain ⟨y, hy, yD⟩ := hY
      have ysub := Y y (hWU y hy) yD
      have ys : y ≠ s := fun e => yD (e ▸ sD)
      refine ⟨y, hy, (card_le_card ?_).trans hDcard, ?_⟩
      · intro t ht
        obtain ⟨tW, a, b⟩ := mem_filter.1 ht
        by_contra tD
        have tsub := Y t (hWU t tW) tD
        have ts : t ≠ s := fun e => tD (e ▸ sD)
        rcases b with b | ⟨m, b1, b2, b3⟩
        · exact tD (inD t (hU.high t (hWU t tW)) (by simpa using ysub (mem_nb.2 b)))
        · have ms : G.Adj s m := by simpa using ysub (mem_nb.2 b1.symm)
          have mH : High G m := three_low b1 b2 ms.symm a ys ts
          have mD := inD m mH ms
          rcases b3 with b3 | b3 | b3
          · exact b3 mH
          · exact yD (b3.2.2 mD).1
          · exact tD (b3.2.2 mD).1
      · rintro ⟨t, tU, a, -, -, -, ⟨m, b1, b2⟩, c⟩
        exfalso
        have ms : G.Adj s m := by simpa using ysub (mem_nb.2 b1.symm)
        exact c m b1 b2 (three_low b1 b2 ms.symm a ys (fun e => tU (e ▸ hs)))
    · push Not at hY
      obtain ⟨v, hv⟩ := hW
      have : (W.filter (QAdj G P v)).card ≤ 4 := by
        have h1 : W.filter (QAdj G P v) ⊆ D.erase v := by
          intro x hx
          obtain ⟨a, b⟩ := mem_filter.1 hx
          exact mem_erase.2 ⟨b.1.symm, hY x a⟩
        have := card_le_card h1
        rw [card_erase_of_mem (hY v hv)] at this
        omega
      exact ⟨v, hv, by omega, fun _ => this⟩

/-! ## Case 3: some degree is at least five -/

lemma case3_card (hG : tree.Free G) {U : V → Prop} (hU : IsComp G U) {s : V} (hs : U s)
    (h5 : 5 ≤ (nb G s).card) : (hn G s).card ≤ 5 := by
  have Hs := hU.high s hs
  by_cases h6 : (nb G s).card = 5
  · exact h6 ▸ hn_card G s
  have UX : ∀ {x}, x ∈ hn G s → U x := fun {x} hx =>
    hU.closed s x hs (mem_hn.1 hx).1 (mem_hn.1 hx).2
  -- adjacent members of `X` have degree three
  have d3 : ∀ x ∈ hn G s, ∀ x' ∈ hn G s, G.Adj x x' → (nb G x).card ≤ 3 := by
    intro x hx x' hx' h
    by_contra hh
    have := nbh2_deg hG (mem_hn.1 hx).1 (mem_hn.1 hx').1.symm h.symm (by omega) (by omega)
    omega
  -- a second common neighbor
  have second : ∀ x ∈ hn G s, ∀ z ∈ hn G s, x ≠ z → ¬ G.Adj x z →
      ∃ t ∈ (nb G x).erase s, G.Adj t z := by
    intro x hx z hz hxz hn'
    have h1 := nbh1_common hG hxz hn' (mem_hn.1 hx).1 (mem_hn.1 hz).1 (mem_hn.1 hx).2
      (mem_hn.1 hz).2
    have h2 : High G x := (mem_hn.1 hx).2
    unfold High at h2
    obtain ⟨t, ht, hts⟩ := exists_mem_ne (s := nb G x ∩ nb G z) (by omega) s
    simp only [mem_inter, mem_nb] at ht
    exact ⟨t, by simp [hts, ht.1], ht.2.symm⟩
  let g : V → V → Finset V := fun x t => (hn G s).filter fun z => z ≠ x ∧ G.Adj t z
  have glow : ∀ x t, G.Adj x t → ¬ High G t → (g x t).card ≤ 1 := by
    intro x t h1 h2
    have : g x t ⊆ (nb G t).erase x := by
      intro z hz
      have := (mem_filter.1 hz).2
      simp [this.1, this.2]
    have := card_le_card this
    rw [card_erase_of_mem (by simpa using h1.symm)] at this
    have := low_card h2
    omega
  by_cases hedge : ∃ x ∈ hn G s, ∃ x' ∈ hn G s, G.Adj x x'
  · obtain ⟨x, hx, x', hx', hadj⟩ := hedge
    have dx := d3 x hx x' hx' hadj
    have xs : s ∈ nb G x := by simpa using (mem_hn.1 hx).1.symm
    have A2 : ((nb G x).erase s).card ≤ 2 := by rw [card_erase_of_mem xs]; omega
    have g1 : ∀ t ∈ (nb G x).erase s, (g x t).card ≤ 1 := by
      intro t ht
      obtain ⟨ts, hxt⟩ := mem_erase.1 ht
      rw [mem_nb] at hxt
      by_cases Ht : High G t
      · -- then `t` lies in `X`
        have tU : U t := hU.closed x t (UX hx) hxt Ht
        have tX : t ∈ hn G s := by
          by_contra hh
          have hst : ¬ G.Adj s t := fun h => hh (mem_hn.2 ⟨h, Ht⟩)
          have := nbh1_deg hG (Ne.symm ts) hst (mem_hn.1 hx).1.symm hxt Hs Ht
          omega
        have dt := d3 t tX x hx hxt.symm
        have : g x t ⊆ ((nb G t).erase s).erase x := by
          intro z hz
          obtain ⟨z1, z2, z3⟩ := mem_filter.1 hz
          have : z ≠ s := (mem_hn.1 z1).1.ne'
          simp [z2, z3, this]
        have := card_le_card this
        rw [card_erase_of_mem (by simp [hxt.symm, (mem_hn.1 hx).1.ne']),
          card_erase_of_mem (by simpa using (mem_hn.1 tX).1.symm)] at this
        omega
      · exact glow x t hxt Ht
    have cover : hn G s ⊆ insert x ((nb G x).erase s ∪ ((nb G x).erase s).biUnion (g x)) := by
      intro z hz
      by_cases h1 : x = z
      · simp [h1]
      by_cases h2 : G.Adj x z
      · have : z ≠ s := (mem_hn.1 hz).1.ne'
        exact mem_insert_of_mem (mem_union_left _ (by simp [this, h2]))
      · obtain ⟨t, ht, htz⟩ := second x hx z hz h1 h2
        exact mem_insert_of_mem (mem_union_right _
          (mem_biUnion.2 ⟨t, ht, mem_filter.2 ⟨hz, Ne.symm h1, htz⟩⟩))
    have c1 := (card_le_card cover).trans (card_insert_le _ _)
    have c2 := card_union_le ((nb G x).erase s) (((nb G x).erase s).biUnion (g x))
    have c3 := card_biUnion_le_card_mul _ _ 1 g1
    omega
  · push Not at hedge
    by_cases h1 : (hn G s).card ≤ 1
    · omega
    obtain ⟨x, hx, x', hx', hne⟩ := one_lt_card.1 (by omega : 1 < (hn G s).card)
    have dx := nbh1_deg hG hne (hedge x hx x' hx') (mem_hn.1 hx).1 (mem_hn.1 hx').1
      (mem_hn.1 hx).2 (mem_hn.1 hx').2
    have xs : s ∈ nb G x := by simpa using (mem_hn.1 hx).1.symm
    have A3 : ((nb G x).erase s).card ≤ 3 := by rw [card_erase_of_mem xs]; omega
    have g1 : ∀ t ∈ (nb G x).erase s, (g x t).card ≤ 1 := by
      intro t ht
      obtain ⟨ts, hxt⟩ := mem_erase.1 ht
      rw [mem_nb] at hxt
      by_cases Ht : High G t
      · exfalso
        have tX : t ∈ hn G s := by
          by_contra hh
          have hst : ¬ G.Adj s t := fun h => hh (mem_hn.2 ⟨h, Ht⟩)
          have := nbh1_deg hG (Ne.symm ts) hst (mem_hn.1 hx).1.symm hxt Hs Ht
          omega
        exact hedge x hx t tX hxt
      · exact glow x t hxt Ht
    have cover : hn G s ⊆ insert x (((nb G x).erase s).biUnion (g x)) := by
      intro z hz
      by_cases h1 : x = z
      · simp [h1]
      obtain ⟨t, ht, htz⟩ := second x hx z hz h1 (hedge x hx z hz)
      exact mem_insert_of_mem (mem_biUnion.2 ⟨t, ht, mem_filter.2 ⟨hz, Ne.symm h1, htz⟩⟩)
    have c1 := (card_le_card cover).trans (card_insert_le _ _)
    have c3 := card_biUnion_le_card_mul _ _ 1 g1
    omega

lemma case3 (hG : tree.Free G) {U : V → Prop} (hU : IsComp G U) {s : V} (hs : U s)
    (h5 : 5 ≤ (nb G s).card) : ∃ P, Local G P U := by
  have Hs := hU.high s hs
  have dist : ∀ v, U v → v = s ∨ G.Adj s v := by
    by_contra hh
    push Not at hh
    obtain ⟨v0, hv0, n1, n2⟩ := hh
    obtain ⟨v, u, a, b, c, d, e⟩ := hU.conn (fun v => v = s ∨ G.Adj s v) ⟨s, hs, Or.inl rfl⟩
      ⟨v0, hv0, by tauto⟩
    push Not at d
    rcases c with rfl | c
    · exact d.2 e
    · have := nbh1_deg hG (Ne.symm d.1) d.2 c.symm e Hs (hU.high u b)
      omega
  have hX := case3_card hG hU hs h5
  set D : Finset V := insert s (hn G s) with hD
  have hDcard : D.card ≤ 6 := (card_insert_le _ _).trans (by omega)
  have inD : ∀ v, U v → v ∈ D := by
    intro v hv
    rcases dist v hv with rfl | h
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_hn.2 ⟨h, hU.high v hv⟩)
  set P : V → V → Prop := fun v u => v ≠ s ∧ G.Adj v u ∧ High G u with hP
  refine ⟨P, ⟨fun v u _ h => h.2, ?_, ?_, ?_⟩⟩
  · intro u v hu hv h
    by_cases vs : v = s
    · subst vs; exact Or.inr ⟨h.ne, h, hU.high v hv⟩
    · exact Or.inl ⟨vs, h.symm, hU.high u hu⟩
  · intro v l hv hl hl' hp
    obtain ⟨y, hy, hys⟩ := exists_mem_ne (s := prot P v) (by omega) s
    obtain ⟨vs, y1, y2⟩ := mem_prot.1 hy
    have sv : G.Adj s v := (dist v hv).resolve_left vs
    have sy : G.Adj s y := (dist y (hU.closed v y hv y1 y2)).resolve_left hys
    have h1 : prot P v ⊆ (nb G v).erase l := by
      intro x hx
      have := mem_prot.1 hx
      refine mem_erase.2 ⟨?_, by simpa using this.2.1⟩
      rintro rfl; exact hl' this.2.2
    have := card_le_card h1
    rw [card_erase_of_mem (by simpa using hl)] at this
    have v4 : 4 ≤ (nb G v).card := by omega
    refine ⟨v4, s, Ne.symm vs, ?_, by omega⟩
    exact (nbh2_sub hG sv sy.symm y1.symm h5 v4 hl (by rintro rfl; exact hl' Hs)).symm
  · intro W hW hWU
    have five : ∀ v ∈ W, (W.filter (QAdj G P v)).card ≤ 5 := by
      intro v hv
      have h1 : W.filter (QAdj G P v) ⊆ D.erase v := by
        intro x hx
        obtain ⟨a, b⟩ := mem_filter.1 hx
        exact mem_erase.2 ⟨b.1.symm, inD x (hWU x a)⟩
      have := card_le_card h1
      rw [card_erase_of_mem (inD v (hWU v hv))] at this
      omega
    obtain ⟨x, hx⟩ := hW
    refine ⟨x, hx, five x hx, ?_⟩
    rintro ⟨t, tU, ht⟩
    have xs : x ≠ s := by
      rintro rfl
      obtain ⟨a1, a2, a3, a4, ⟨m, a5, a6⟩, -⟩ := ht
      have := nbh1_deg hG a1 a4 a5 a6 a2 a3
      omega
    have sx : G.Adj s x := (dist x (hWU x hx)).resolve_left xs
    have hs1 : s ∈ hn G x := mem_hn.2 ⟨sx.symm, Hs⟩
    have only : ∀ y, G.Adj x y → High G y → y = s := fun y h1 h2 =>
      card_le_one.1 (linked_hn hG ht) y (mem_hn.2 ⟨h1, h2⟩) s hs1
    -- all neighbors of `x` other than `s` are neighbors of `t`
    have eqv : nb G x ∩ nb G t = (nb G x).erase s := by
      apply eq_of_subset_of_card_le
      · intro y hy
        simp only [mem_inter, mem_nb] at hy
        refine mem_erase.2 ⟨?_, by simpa using hy.1⟩
        rintro rfl; exact ht.2.2.2.2.2 y hy.1.symm hy.2.symm Hs
      · rw [card_erase_of_mem (by simpa using sx.symm)]
        have := linked_common hG ht
        omega
    have h1 : W.filter (QAdj G P x) ⊆ {s} := by
      intro z hz
      obtain ⟨zW, xz, -⟩ := mem_filter.1 hz
      by_contra zs
      rw [mem_singleton] at zs
      have zU := hWU z zW
      have sz : G.Adj s z := (dist z zU).resolve_left zs
      have nxz : ¬ G.Adj x z := fun h => zs (only z h (hU.high z zU))
      have c := nbh1_common hG xz nxz sx sz ht.2.1 (hU.high z zU)
      have hx3 := ht.2.1
      unfold High at hx3
      obtain ⟨m, hm, ms⟩ := exists_mem_ne (s := nb G x ∩ nb G z) (by omega) s
      simp only [mem_inter, mem_nb] at hm
      have : m ∈ nb G x ∩ nb G t := by rw [eqv]; simp [ms, hm.1]
      simp only [mem_inter, mem_nb] at this
      have mH := three_low hm.1.symm hm.2.symm this.2.symm xz ht.1 (fun e => tU (e ▸ zU))
      exact ms (only m hm.1 mH)
    exact (card_le_card h1).trans (by simp)

end StarSix
