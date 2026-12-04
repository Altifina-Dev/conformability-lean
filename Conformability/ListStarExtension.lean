import Conformability.Hall
import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Order.Minimal

/-! Extending a proper edge list-coloring over one star, for Lemma 3.3. -/

namespace Conformability

open Finset SimpleGraph
open scoped Classical

variable {V C : Type*} [Fintype V]

/-- Proper edge coloring from a palette at each vertex, written on adjacent ordered pairs. -/
structure ListEdgeColoring (K : SimpleGraph V) (P : V → Finset C) where
  label : V → V → C
  symm : ∀ u v, label u v = label v u
  proper : ∀ x y z, K.Adj x y → K.Adj x z → label x y = label x z → y = z
  permitted : ∀ x y, K.Adj x y → label x y ∈ P x

namespace ListEdgeColoring

variable {K : SimpleGraph V} {P : V → Finset C}

noncomputable def used (p : ListEdgeColoring K P) (v : V) :=
  (K.neighborFinset v).image (p.label v)

noncomputable def free (p : ListEdgeColoring K P) (v : V) := P v \ p.used v

theorem used_subset (p : ListEdgeColoring K P) (v : V) : p.used v ⊆ P v := by
  intro c hc
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hc
  exact p.permitted _ _ ((K.mem_neighborFinset _ _).mp hw)

theorem used_card (p : ListEdgeColoring K P) (v : V) : (p.used v).card = K.degree v := by
  unfold used
  apply card_image_of_injOn
  intro y hy z hz eq
  exact p.proper v y z ((K.mem_neighborFinset _ _).mp hy) ((K.mem_neighborFinset _ _).mp hz) eq

theorem free_card (p : ListEdgeColoring K P) (v : V) : (p.free v).card = (P v).card - K.degree v := by
  rw [free,card_sdiff_of_subset (p.used_subset v),p.used_card]

theorem old_in_used (p : ListEdgeColoring K P) {x y : V} (h : K.Adj x y) :
    p.label x y ∈ p.used x :=
  mem_image.mpr ⟨y,(K.mem_neighborFinset _ _).mpr h,rfl⟩

/-- The star has exactly the given leaves, apart from its center itself. -/
def starOn (v : V) (N : Finset V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ ((x = v ∧ y ∈ N) ∨ (y = v ∧ x ∈ N))
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Apply a Hall assignment on a fresh star, preserving every old edge color. -/
theorem extend_star [Nonempty C] (p : ListEdgeColoring K P) (v : V) (N : Finset V)
    (absent : ∀ y ∈ N, ¬ K.Adj v y) (f : N ↪ C)
    (center : ∀ y : N, f y ∈ p.free v) (leaf : ∀ y : N, f y ∈ p.free y.val) :
    ∃ q : ListEdgeColoring (K ⊔ starOn v N) P,
      (∀ x y, K.Adj x y → q.label x y = p.label x y) ∧
      ∀ y : N, y.val ≠ v → q.label v y.val = f y := by
  classical
  let assigned (w : V) := if h : w ∈ N then f ⟨w,h⟩ else Classical.arbitrary C
  let added (x y : V) := if x = v then assigned y else if y = v then assigned x else Classical.arbitrary C
  let paint (x y : V) := if K.Adj x y then p.label x y else added x y
  have kept (x y : V) (h : K.Adj x y) : paint x y = p.label x y := by simp [paint,h]
  have side (y : N) : paint v y.val = f y := by simp [paint,absent _ y.property,added,assigned,y.property]
  have sym (x y : V) : paint x y = paint y x := by
    by_cases h : K.Adj x y
    · rw [kept _ _ h,kept _ _ h.symm,p.symm]
    have rev : ¬ K.Adj y x := fun a => h a.symm
    simp only [paint,ite_eq_right h,ite_eq_right rev]
    by_cases xv : x = v <;> by_cases yv : y = v <;> simp [added,xv,yv]
  have fresh (x y : V) (h : (starOn v N).Adj x y) : paint x y ∈ p.free x := by
    rcases h.2 with ⟨rfl,hy⟩ | ⟨rfl,hx⟩
    · exact (side ⟨y,hy⟩).symm ▸ center ⟨y,hy⟩
    · rw [sym,side ⟨x,hx⟩]
      exact leaf ⟨x,hx⟩
  have proper (x y z : V) (hy : (K ⊔ starOn v N).Adj x y)
      (hz : (K ⊔ starOn v N).Adj x z) (eq : paint x y = paint x z) : y = z := by
    rcases hy with a | a <;> rcases hz with b | b
    · rw [kept _ _ a,kept _ _ b] at eq
      exact p.proper _ _ _ a b eq
    · rw [kept _ _ a] at eq
      exact False.elim ((mem_sdiff.mp (fresh _ _ b)).2 (eq ▸ p.old_in_used a))
    · rw [kept _ _ b] at eq
      exact False.elim ((mem_sdiff.mp (fresh _ _ a)).2 (eq.symm ▸ p.old_in_used b))
    · by_cases xv : x = v
      · subst x
        have yn : y ∈ N := a.2.elim And.right (fun h => False.elim (a.1 h.1.symm))
        have zn : z ∈ N := b.2.elim And.right (fun h => False.elim (b.1 h.1.symm))
        rw [side ⟨y,yn⟩,side ⟨z,zn⟩] at eq
        exact congrArg Subtype.val (f.injective eq)
      · have yv : y = v := a.2.elim (fun h => False.elim (xv h.1)) And.left
        have zv : z = v := b.2.elim (fun h => False.elim (xv h.1)) And.left
        exact yv.trans zv.symm
  refine ⟨⟨paint,sym,proper,?_⟩,kept,fun y _ => side y⟩
  intro x y h
  rcases h with a | a
  · rw [kept _ _ a]; exact p.permitted _ _ a
  · exact (mem_sdiff.mp (fresh _ _ a)).1

/-- Greedy addition of any new edge is enough when there is a joint free label for
each missing edge of each partially colored intermediate graph. -/
theorem finish_by_single_edges [Nonempty C] {H : SimpleGraph V} (start : K ≤ H)
    (initial : Nonempty (ListEdgeColoring K P))
    (step : ∀ J : SimpleGraph V, K ≤ J → J ≤ H → ∀ p : ListEdgeColoring J P,
      ∀ x y, H.Adj x y → ¬ J.Adj x y → ∃ c, c ∈ p.free x ∧ c ∈ p.free y) :
    Nonempty (ListEdgeColoring H P) := by
  classical
  let good (J : SimpleGraph V) := J ≤ H ∧ Nonempty (ListEdgeColoring J P)
  obtain ⟨J,kj,mx⟩ := Finite.exists_le_maximal (p := good) (a := K) (show good K from ⟨start,initial⟩)
  have jh := mx.1.1
  obtain ⟨p⟩ := mx.1.2
  suffices H ≤ J by exact (le_antisymm jh this) ▸ ⟨p⟩
  intro x y xy
  by_contra absent
  obtain ⟨c,cx,cy⟩ := step J kj jh p x y xy absent
  let N : Finset V := {y}
  let f : N ↪ C := ⟨fun _ => c, fun a b _ => Subtype.ext (by
    have h₁ : a.val = y := mem_singleton.mp a.property
    have h₂ : b.val = y := mem_singleton.mp b.property
    exact h₁.trans h₂.symm)⟩
  obtain ⟨q,_,_⟩ := p.extend_star x N (fun z hz => (mem_singleton.mp hz).symm ▸ absent)
    f (fun _ => cx) (fun z => (mem_singleton.mp z.property).symm ▸ cy)
  have sub : starOn x N ≤ H := by
    intro a b h
    rcases h.2 with ⟨rfl,hb⟩ | ⟨rfl,ha⟩
    · exact (mem_singleton.mp hb).symm ▸ xy
    · exact (mem_singleton.mp ha).symm ▸ xy.symm
  have back : J ⊔ starOn x N ≤ J := mx.2 (show good _ from ⟨sup_le jh sub,⟨q⟩⟩) le_sup_left
  exact absent (back (Or.inr ⟨xy.ne,.inl ⟨rfl,mem_singleton_self _⟩⟩))

end ListEdgeColoring
end Conformability
