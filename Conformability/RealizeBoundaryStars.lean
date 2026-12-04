import Conformability.ManyBoundaryStars
import Conformability.ColorBoundaryStar

namespace Conformability.CrossingSelection
open SimpleGraph Finset
open scoped Classical

variable {V C : Type*} [Fintype C] [DecidableEq C] [Nonempty C] {G : SimpleGraph V}

/-- Extend a single actual partial coloring on every edge of the remaining
stars, exhaust the center palettes and retain the exact formula for
the surviving requests at every vertex of the graph. -/
theorem color_all_boundary_stars (Q : PartialTotalColoring G C) (Y W : Finset V) (apart : Disjoint Y W)
    (N : Y → Finset W) (S : Finset G.edgeSet) (P : Y → Finset C) (F : W → Finset C)
    (adj : ∀ (y : Y) (w : N y), G.Adj y.val w.val.val)
    (edges : ∀ e : G.edgeSet, e∈S ↔ ∃ (y : Y) (w : N y), e.val=s(y.val,w.val.val))
    (unused : ∀ e : S, Q.edge e.val=none)
    (center : ∀ y i, i∈P y → Q.Free y.val i) (leaf : ∀ w i, i∉F w → Q.Free w.val i)
    (a b : ℕ) (rows : ∀ y, (N y).card=(P y).card)
    (rowMiss : ∀ w, (F w).card≤a) (colMiss : ∀ i, (univ.filter (fun w => i∈F w)).card≤b)
    (room : ∀ y, a+b+2*Y.card<(P y).card) :
    ∃ (R : PartialTotalColoring G C) (g : ∀ y, ↥(N y) ≃ ↥(P y)),
      R.vertex=Q.vertex ∧ (∀ e∉S, R.edge e=Q.edge e) ∧ (∀ e i, Q.edge e=some i → R.edge e=some i) ∧
      (∀ (y : Y) (w : N y), R.edge ⟨s(y.val,w.val.val),G.mem_edgeSet.mpr (adj y w)⟩=some (g y w).val ∧ (g y w).val∉F w.val) ∧
      (∀ y i, i∈P y → ¬R.Free y.val i) ∧
      ∀ v i, R.Free v i ↔ Q.Free v i ∧ ∀ (y : Y) (w : N y), v∈s(y.val,w.val.val) → (g y w).val≠i := by
  classical
  obtain ⟨g,good,distinct⟩ := assign_boundary_stars N P F a b rows rowMiss colMiss (by simpa only [Fintype.card_coe] using room)
  let pair (y : Y) (w : N y) : G.edgeSet := ⟨s(y.val,w.val.val),adj y w⟩
  have pair_mem (y : Y) (w : N y) : pair y w∈S := (edges _).mpr ⟨y,w,rfl⟩
  have rep (e : S) := (edges e.val).mp e.property
  choose y w pair_eq using rep
  let f (e : S) := (g (y e) (w e)).val
  have unique {u z : Y} {a : N u} {b : N z} (eq : s(u.val,a.val.val)=s(z.val,b.val.val)) : u=z ∧ a.val=b.val := by
    rcases Sym2.eq_iff.mp eq with h|h
    · exact ⟨Subtype.ext h.1,Subtype.ext h.2⟩
    · exact (Finset.disjoint_left.mp apart u.property (h.1 ▸ b.val.property)).elim
  have atPair (u : Y) (a : N u) : f ⟨pair u a,pair_mem u a⟩=(g u a).val := by
    let e : S := ⟨pair u a,pair_mem u a⟩
    obtain ⟨id,leafEq⟩ := unique (pair_eq e).symm
    change (g (y e) (w e)).val=(g u a).val
    have congr {z u : Y} (v : N z) (b : N u) (one : z=u) (two : v.val=b.val) : (g z v).val=(g u b).val := by
      subst u;exact congrArg (fun t => (g z t).val) (Subtype.ext two)
    exact congr _ _ id leafEq
  have fFree (e : S) (v) (hv : v∈e.val.val) : Q.Free v (f e) := by
    rw [pair_eq e,Sym2.mem_iff] at hv
    rcases hv with rfl|rfl
    · exact center _ _ (g _ _).property
    · exact leaf _ _ (good _ _)
  have fInj (e e' : S) (v) (hv : v∈e.val.val) (hv' : v∈e'.val.val) (eq : f e=f e') : e=e' := by
    rw [pair_eq e,Sym2.mem_iff] at hv
    rw [pair_eq e',Sym2.mem_iff] at hv'
    apply Subtype.ext;apply Subtype.ext
    rw [pair_eq e,pair_eq e']
    have same {u z : Y} (a : N u) (b : N z) (hu : u=z) (hc : (g u a).val=(g z b).val) : a.val=b.val := by
      subst z;exact congrArg Subtype.val ((g u).injective (Subtype.ext hc))
    rcases hv with h|h <;> rcases hv' with k|k
    · have uu : y e=y e' := Subtype.ext (h.symm.trans k)
      rw [congrArg Subtype.val uu,congrArg Subtype.val (same _ _ uu eq)]
    · exact (Finset.disjoint_left.mp apart (y e).property ((h.symm.trans k) ▸ (w e').val.property)).elim
    · exact (Finset.disjoint_left.mp apart (y e').property ((k.symm.trans h) ▸ (w e).val.property)).elim
    · have vv : (w e).val=(w e').val := Subtype.ext (h.symm.trans k)
      rw [congrArg Subtype.val (distinct _ _ _ _ vv eq),congrArg Subtype.val vv]
  obtain ⟨R,vert,paint,outside,prev,requests⟩ := Q.color_edges S f unused fFree fInj
  have own (u : Y) (a : N u) : R.edge (pair u a)=some (g u a).val :=
    (paint ⟨_,pair_mem u a⟩).trans (congrArg some (atPair u a))
  refine ⟨R,g,vert,outside,prev,fun u a => ⟨own u a,good u a⟩,?_,?_⟩
  · intro u i hi free
    obtain ⟨a,eq⟩ := (g u).surjective ⟨i,hi⟩
    exact free.2 _ (Sym2.mem_mk_left _ _) ((own u a).trans (congrArg (fun t : P u => some t.val) eq))
  · intro v i
    rw [requests]
    apply and_congr_right
    intro _
    constructor
    · intro ok u a hv eq
      exact ok ⟨_,pair_mem u a⟩ hv ((atPair u a).trans eq)
    · intro ok e hv
      exact ok (y e) (w e) (pair_eq e ▸ hv)
end Conformability.CrossingSelection
