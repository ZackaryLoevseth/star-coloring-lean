module

public import StarSix.Main
public import Mathlib.Order.Lattice.Nat

/-! # Comparison with a second translation of the statements

Everything in the namespace `Outside` down to the first `end Outside` was written by Google's
Gemini from the text of the results alone. Only the lines above and below this comment, which
make the file a module and import Mathlib, were changed.
-/

@[expose] public section

namespace Outside

/-- Renders "a proper vertex coloring" of a graph G: adjacent vertices receive distinct colors. -/
def IsProperColoring {V C : Type} (G : SimpleGraph V) (c : V → C) : Prop :=
  ∀ u v : V, G.Adj u v → c u ≠ c v

/-- Renders "path on four vertices (a subgraph, not necessarily induced)" and
"path x y z w on four vertices of G": four pairwise distinct vertices x, y, z, w
with edges xy, yz, and zw in G (allowing other edges among x, y, z, w in G). -/
def IsPath4 {V : Type} (G : SimpleGraph V) (x y z w : V) : Prop :=
  x ≠ y ∧ x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w ∧ z ≠ w ∧
  G.Adj x y ∧ G.Adj y z ∧ G.Adj z w

/-- Renders "receives only two colors" for a four-vertex path under a proper coloring c:
all four vertices take colors from some pair {a, b} of at most two colors
(equivalently, under a proper coloring of a 4-vertex path, exactly two distinct colors). -/
def ReceivesAtMostTwoColors {V C : Type} (c : V → C) (x y z w : V) : Prop :=
  ∃ a b : C,
    (c x = a ∨ c x = b) ∧
    (c y = a ∨ c y = b) ∧
    (c z = a ∨ c z = b) ∧
    (c w = a ∨ c w = b)

/-- Renders "A star coloring of a graph G is a proper vertex coloring in which no path on
four vertices (a subgraph, not necessarily induced) receives only two colors." -/
def IsStarColoring {V C : Type} (G : SimpleGraph V) (c : V → C) : Prop :=
  IsProperColoring G c ∧
  ∀ x y z w : V, IsPath4 G x y z w → ¬ ReceivesAtMostTwoColors c x y z w

/-- Renders "G is star k-choosable if for every assignment of a list L(v) of at least k
colors to each vertex v there is a star coloring that gives each v a color from L(v)." -/
def IsStarChoosable {V : Type} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ (C : Type) (L : V → Finset C),
    (∀ v : V, k ≤ (L v).card) →
    ∃ c : V → C, (∀ v : V, c v ∈ L v) ∧ IsStarColoring G c

/-- Renders "The star choice number ch_s(G) is the least such k." -/
noncomputable def starChoiceNumber {V : Type} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | IsStarChoosable G k}

/-- Renders the seven vertices of T: "a path a, b, c, two further leaves at a and
two further leaves at c." -/
inductive TVertex : Type
  | a
  | b
  | c
  | a₁
  | a₂
  | c₁
  | c₂

/-- Renders the six generating edges of T: "a path a, b, c, two further leaves at a and
two further leaves at c." -/
def TEdge : TVertex → TVertex → Prop
  | .a, .b => True
  | .b, .c => True
  | .a, .a₁ => True
  | .a, .a₂ => True
  | .c, .c₁ => True
  | .c, .c₂ => True
  | _, _ => False

/-- Renders "Let T be the tree with seven vertices that has exactly two vertices of degree 3,
and these two have a common neighbor of degree 2: a path a, b, c, two further leaves at a
and two further leaves at c." -/
def T : SimpleGraph TVertex :=
  SimpleGraph.fromRel TEdge

/-- Renders having a "subgraph isomorphic to H (not necessarily induced)": an injective map
from the vertices of H into the vertices of G that preserves adjacency. -/
def HasSubgraphIso {U V : Type} (G : SimpleGraph V) (H : SimpleGraph U) : Prop :=
  ∃ f : U → V, Function.Injective f ∧ ∀ u₁ u₂ : U, H.Adj u₁ u₂ → G.Adj (f u₁) (f u₂)

/-- Renders "A graph is T-free if it has no subgraph isomorphic to T (not necessarily induced)." -/
def IsTFree {V : Type} (G : SimpleGraph V) : Prop :=
  ¬ HasSubgraphIso G T

/-- Renders graph containment on the same vertex set ("containing G" / "contained in ..."). -/
def IsSubgraphOn {V : Type} (H₁ H₂ : SimpleGraph V) : Prop :=
  ∀ u v : V, H₁.Adj u v → H₂.Adj u v

/-- Renders "the square of G": the simple graph on the vertices of G in which two distinct
vertices are adjacent if and only if their distance in G is 1 or 2. -/
def Square {V : Type} (G : SimpleGraph V) : SimpleGraph V :=
  SimpleGraph.fromRel (fun u v : V => G.Adj u v ∨ ∃ w : V, G.Adj u w ∧ G.Adj w v)

/-- Renders a vertex v having "at most k Q-neighbors in W". -/
def HasAtMostNeighborsIn {V : Type} (Q : SimpleGraph V) (W : Set V) (v : V) (k : ℕ) : Prop :=
  ∃ S : Finset V, (∀ u : V, u ∈ W → Q.Adj v u → u ∈ S) ∧ S.card ≤ k

/-- Renders "Theorem 1. Let G be a T-free graph. There is a graph Q on the vertices of G,
containing G and contained in the square of G, such that (a) for every path x y z w on four
vertices of G, xz or yw is an edge of Q, and (b) every nonempty set W of vertices of G
contains a vertex with at most five Q-neighbors in W."
(Together with "All graphs are finite and simple.") -/
def Theorem_1 : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V),
    IsTFree G →
    ∃ Q : SimpleGraph V,
      IsSubgraphOn G Q ∧
      IsSubgraphOn Q (Square G) ∧
      (∀ x y z w : V, IsPath4 G x y z w → Q.Adj x z ∨ Q.Adj y w) ∧
      (∀ W : Set V, W.Nonempty → ∃ v : V, v ∈ W ∧ HasAtMostNeighborsIn Q W v 5)

/-- Renders "Every T-free graph is star k-choosable" (together with "All graphs are finite
and simple"). -/
def AllTFreeStarChoosable (k : ℕ) : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V), IsTFree G → IsStarChoosable G k

/-- Renders "Theorem 2. Every T-free graph is star 6-choosable, and 6 can't be replaced by 5." -/
def Theorem_2 : Prop :=
  AllTFreeStarChoosable 6 ∧ ¬ AllTFreeStarChoosable 5

end Outside

/-! The two statements follow from the theorems proved here. -/

namespace Outside
open Finset Classical

/-- The vertices of `T` as vertices of `StarSix.tree`. -/
def toFin : TVertex → Fin 7
  | .a => 0 | .b => 1 | .c => 2 | .a₁ => 3 | .a₂ => 4 | .c₁ => 5 | .c₂ => 6

lemma toFin_inj : Function.Injective toFin := by
  intro u v h; cases u <;> cases v <;> first | rfl | (exact absurd h (by decide))

lemma toFin_adj {u v : TVertex} (h : T.Adj u v) : StarSix.tree.Adj (toFin u) (toFin v) := by
  obtain ⟨-, h⟩ := h
  cases u <;> cases v <;> simp [TEdge] at h <;> simp [StarSix.tree, toFin]

lemma free {V : Type} {G : SimpleGraph V} (h : IsTFree G) : StarSix.tree.Free G := by
  rintro ⟨f⟩
  exact h ⟨fun u => f (toFin u), fun _ _ e => toFin_inj (f.injective e),
    fun _ _ e => f.toHom.map_adj (toFin_adj e)⟩

lemma star {V C : Type} {G : SimpleGraph V} {c : V → C} (h : StarSix.IsStarColoring G c) :
    IsStarColoring G c := by
  refine ⟨h.1, ?_⟩
  rintro x y z w ⟨-, h1, h2, -, h3, -, e1, e2, e3⟩ ⟨a, b, c1, c2, c3, c4⟩
  have h4 := h.2 x y z w e1 e2 e3 h1 h2 h3
  have h5 : ({c x, c y, c z, c w} : Finset C) ⊆ {a, b} := by
    intro t; simp only [mem_insert, mem_singleton]
    rintro (rfl | rfl | rfl | rfl) <;> assumption
  have := (card_le_card h5).trans card_le_two
  omega

theorem theorem_1 : Theorem_1 := by
  intro V _ G hG
  have := Fintype.ofFinite V
  obtain ⟨Q, h1, h2, h3, h4⟩ := StarSix.auxiliary_graph (free hG)
  refine ⟨Q, fun u v h => h1 h, fun u v h => ⟨h.ne, Or.inl (h2 u v h)⟩, ?_, ?_⟩
  · rintro x y z w ⟨-, a, b, -, c, -, e1, e2, e3⟩
    exact h3 x y z w e1 e2 e3 a b c
  · rintro W ⟨w, hw⟩
    obtain ⟨v, hv, h⟩ := h4 (univ.filter (· ∈ W)) ⟨w, by simp [hw]⟩
    exact ⟨v, by simpa using hv, _, fun u hu huv => mem_filter.2 ⟨by simp [hu], huv⟩, h⟩

theorem theorem_2 : Theorem_2 := by
  constructor
  · intro V _ G hG C L hL
    have := Fintype.ofFinite V
    obtain ⟨φ, h1, h2⟩ := StarSix.star_list_coloring (free hG) L hL
    exact ⟨φ, h1, star h2⟩
  · intro H
    have hf : IsTFree (⊤ : SimpleGraph (Fin 6)) := by
      rintro ⟨f, hf, h⟩
      have hs : Function.Injective fun p : Fin 7 =>
          f (![.a, .b, .c, .a₁, .a₂, .c₁, .c₂] p) := by
        apply hf.comp
        intro p q; fin_cases p <;> fin_cases q <;> simp
      have := Fintype.card_le_of_injective _ hs
      simp at this
    obtain ⟨c, -, h, -⟩ := H (Fin 6) ⊤ hf (Fin 5) (fun _ => univ) (by simp)
    have : Function.Injective c := by
      intro a b hab
      by_contra hne
      exact h a b (by simpa using hne) hab
    have := Fintype.card_le_of_injective c this
    simp at this

end Outside
