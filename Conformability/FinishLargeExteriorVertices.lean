import Conformability.RecolorLowGroups
import Conformability.OddCorePreparation

/-! Extending the fixed high labels and completing both shores of the vertex coloring. -/

namespace Conformability

open SimpleGraph Finset
open scoped Classical

private theorem fixed_fiber {V C : Type*} [Fintype V] (f g : V → C) (F : Finset C)
    (same : ∀ v, f v ∈ F → g v=f v) (sizes : ∀ i, boundaryGroupSize f i = boundaryGroupSize g i)
    (i : C) (hi : i ∈ F) (v : V) : f v=i ↔ g v=i := by
  classical
  let A := univ.filter (fun v => f v=i)
  let B := univ.filter (fun v => g v=i)
  have sub : A ⊆ B := fun z hz => mem_filter.mpr ⟨mem_univ _,(same z ((mem_filter.mp hz).2 ▸ hi)).trans (mem_filter.mp hz).2⟩
  have eq : A = B := eq_of_subset_of_card_le sub (sizes i).symm.le
  have h : v ∈ A ↔ v ∈ B := eq ▸ Iff.rfl
  simpa [A,B] using h

/-- Once the high colors have been placed, the two Hall matches for ordinary
groups and the final exterior injection give the actual proper coloring of G.
The bans at every vertex may include both boundary and high–high edge labels. -/
theorem finish_large_exterior_vertices {S U C : Type*} [Fintype S] [Fintype U] [Fintype C]
    (G : SimpleGraph (S ⊕ U)) [DecidableRel G.Adj] (P F : Finset C)
    (base : (shoreGraph G).Coloring C) (ban : S ⊕ U → Finset C)
    (Z : Finset U) (given : Z ↪ C) (t k : ℕ)
    (sizes : ∀ i, boundaryGroupSize (fun v => base v) i = if i ∈ P then 2 else 1)
    (keep : ∀ v, base v ∈ F → base v ∉ ban (.inl v))
    (row : ∀ v, base v ∉ F → (ban (.inl v)).card ≤ t)
    (col : ∀ i, (univ.filter (fun v => base v ∉ F ∧ i ∈ ban (.inl v))).card ≤ k)
    (pairRoom : 2*t+k < (P \ F).card) (singleRoom : 2*t+k < (P ∪ F)ᶜ.card)
    (outerHigh : ∀ z, given z ∈ F ∧ given z ∉ ban (.inr z.val))
    (highNonneighbors : ∀ z s, base s=given z → ¬G.Adj (.inr z.val) (.inl s))
    (extRoom : ∀ u ∉ Z, Fintype.card U + (ban (.inr u)).card +
      (univ.filter (fun s : S => G.Adj (.inr u) (.inl s))).card ≤ Fintype.card C) :
    ∃ c : G.Coloring C,
      (∀ v, c v ∉ ban v) ∧ (∀ s, base s ∈ F → c (.inl s)=base s) ∧
      (∀ z : Z, c (.inr z.val)=given z) ∧ Function.Injective (fun u => c (.inr u)) ∧
      ∀ i, boundaryGroupSize (fun s => c (.inl s)) i = if i ∈ P then 2 else 1 := by
  classical
  obtain ⟨f,same,inner,counts⟩ := recolor_low_groups (shoreGraph G) base P F (fun s => ban (.inl s)) t k sizes keep row col pairRoom singleRoom
  let neighbors (u : U) := univ.filter (fun s : S => G.Adj (.inr u) (.inl s))
  let outerBan (u : U) := ban (.inr u) ∪ (neighbors u).image f
  have fixed (z : Z) : given z ∉ outerBan z.val := by
    intro hit
    rcases mem_union.mp hit with used | adj
    · exact (outerHigh z).2 used
    · obtain ⟨s,hs,eq⟩ := mem_image.mp adj
      have was := (fixed_fiber base f F same (fun i => (sizes i).trans (counts i).symm) (given z) (outerHigh z).1 s).mpr eq
      exact highNonneighbors z s was (mem_filter.mp hs).2
  obtain ⟨g,marked,free⟩ := extend_exterior_injection Z given outerBan fixed (fun u hu => by
    have a := card_union_le (ban (.inr u)) ((neighbors u).image f)
    have b := card_image_le (s := neighbors u) (f := f)
    have avail : Fintype.card U+(ban (.inr u)).card+(neighbors u).card ≤ Fintype.card C := extRoom u hu
    change Fintype.card U+(ban (.inr u) ∪ (neighbors u).image f).card ≤ _
    omega)
  have cross (u : U) (s : S) (h : G.Adj (.inr u) (.inl s)) : g u ≠ f s := fun eq =>
    free u (mem_union_right _ (mem_image.mpr ⟨s,mem_filter.mpr ⟨mem_univ _,h⟩,eq.symm⟩))
  let c : G.Coloring C := ⟨Sum.elim f g,by
    rintro (s|u) (v|w) h
    · exact f.valid h
    · exact (cross w s h.symm).symm
    · exact cross u v h
    · exact fun eq => h.ne (congrArg Sum.inr (g.injective eq))⟩
  refine ⟨c,?_,same,marked,g.injective,counts⟩
  rintro (s|u)
  · exact inner s
  · exact fun h => free u (mem_union_left _ h)

end Conformability
