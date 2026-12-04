import Conformability.ColorBoundaryEdges

namespace Conformability.PartialTotalColoring

open SimpleGraph Finset
open scoped Classical

variable {V C : Type*} {G : SimpleGraph V} [DecidableEq C]

/-- At a center with an exact palette, the Hall bijection exhausts the
remaining colors. For each label, at most one vertex other than the center
loses that label. Both assertions refer to the same partial total coloring. -/
theorem color_star (P : PartialTotalColoring G C) (center : V) (S : Finset G.edgeSet)
    (star : ∀ e : S, center ∈ e.val.val) (unused : ∀ e : S, P.edge e.val = none)
    (palette : Finset C) (row : S → Finset ↥palette)
    (free : ∀ (e : S) (c : palette), c ∈ row e → ∀ v ∈ e.val.val, P.Free v c.val)
    (a b : ℕ) (size : S.card = palette.card)
    (rowMiss : ∀ e, palette.card - (row e).card ≤ a)
    (colMiss : ∀ c, (univ.filter fun e => c ∉ row e).card ≤ b) (room : a+b < palette.card) :
    ∃ (Q : PartialTotalColoring G C) (f : S ≃ ↥palette), Q.vertex = P.vertex ∧
      (∀ e, f e ∈ row e ∧ Q.edge e.val = some (f e).val) ∧ (∀ e ∉ S, Q.edge e = P.edge e) ∧
      (∀ c ∈ palette, ¬ Q.Free center c) ∧
      (∀ v c, Q.Free v c ↔ P.Free v c ∧ ∀ e : S, v ∈ e.val.val → (f e).val ≠ c) ∧
      ∀ c v w, v ≠ center → w ≠ center → P.Free v c → P.Free w c →
        ¬ Q.Free v c → ¬ Q.Free w c → v = w := by
  classical
  obtain ⟨assign, good⟩ := hall_of_bounded_omissions row a b (by simpa using size.le)
    (by simpa only [Fintype.card_coe] using rowMiss) colMiss (by simpa using room)
  let f : S ≃ ↥palette := Equiv.ofBijective assign
    ((Fintype.bijective_iff_injective_and_card assign).mpr ⟨assign.injective, by simpa using size⟩)
  obtain ⟨Q, hv, inside, outside, _, requests⟩ := P.color_edges S (fun e => (f e).val)
    unused (fun e => free e _ (good e)) (fun e e' v _ _ eq => f.injective (Subtype.ext eq))
  refine ⟨Q, f, hv, fun e => ⟨good e, inside e⟩, outside, ?_, requests, ?_⟩
  · intro c hc avail
    obtain ⟨e, he⟩ := f.surjective ⟨c,hc⟩
    exact ((requests _ _).mp avail).2 e (star e) (congrArg Subtype.val he)
  · intro c v w vc wc initialV initialW lostV lostW
    have struck (v : V) (initial : P.Free v c) (lost : ¬ Q.Free v c) :
        ∃ e : S, v ∈ e.val.val ∧ (f e).val = c := by
      by_contra! h
      exact lost ((requests _ _).mpr ⟨initial, h⟩)
    obtain ⟨e, ve, ec⟩ := struck v initialV lostV
    obtain ⟨e', we, ec'⟩ := struck w initialW lostW
    have eq : e = e' := f.injective (Subtype.ext (ec.trans ec'.symm))
    subst e'
    have pair := ((Sym2.mem_and_mem_iff (Ne.symm vc)).mp ⟨star e, ve⟩).symm.trans
      ((Sym2.mem_and_mem_iff (Ne.symm wc)).mp ⟨star e, we⟩)
    exact (Sym2.eq_iff.mp pair).elim And.right (fun h => (wc h.1.symm).elim)

end Conformability.PartialTotalColoring
