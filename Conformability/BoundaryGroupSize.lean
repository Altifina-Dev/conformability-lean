import Conformability.Parity

namespace Conformability

open Finset
open scoped Classical

noncomputable def boundaryGroupSize {V C : Type*} [Fintype V] (f : V → C) (i : C) :=
  (univ.filter (fun v => f v=i)).card

theorem boundaryGroupSize_fin {V : Type*} [Fintype V] {D : ℕ} (f : V → Fin (D+1)) (i) :
    boundaryGroupSize f i = colorClassSize f i :=
  congrArg Finset.card (filter_congr_decidable _ _ _)

theorem equal_of_singleton_group {V C : Type*} [Fintype V] (f : V → C) (i : C)
    (size : boundaryGroupSize f i=1) {x y : V} (hx : f x=i) (hy : f y=i) : x=y := by
  obtain ⟨z,hz⟩ := card_eq_one.mp size
  have hit {v} (h : f v=i) : v=z := mem_singleton.mp (hz ▸ mem_filter.mpr ⟨mem_univ _,h⟩)
  exact (hit hx).trans (hit hy).symm

end Conformability
