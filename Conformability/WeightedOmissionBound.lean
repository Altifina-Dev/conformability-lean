import Conformability.HighPairBoundary
import Conformability.WeightedPhysicalBoundary

namespace Conformability.PhysicalBoundaryData

open SimpleGraph Finset
open scoped Classical

variable {S X : Type*} [Fintype S] [Fintype X] {G : SimpleGraph (S ⊕ X)} [DecidableRel G.Adj]
    {D k : ℕ} {A : Finset S} {O : Finset (Fin (D+1))}

/-- For a fixed color the path loads at its vertices sum to at most twice
the maximum load, since there are at most two such vertices. Its
boundary edges contribute the separately bounded weight, and high-to-high
edges contribute zero. -/
theorem weighted_omission_bound (p : PhysicalBoundaryData G D A univ O k) (c : G.Coloring (Fin (D+1)))
    (P : S → Finset (Fin (D+1))) (low : ∀ v ∉ A, P v=p.innerPalette c v)
    (w : S → ℝ) (b : ℝ) (bp : 0 ≤ b) (nonneg : ∀ v, 0 ≤ w v) (weight : ∀ v, w v ≤ b)
    (zero : ∀ v ∈ A, w v=0) (classes : ∀ i, (univ.filter (fun v : S => c (.inl v)=i)).card ≤ 2)
    (i : Fin (D+1)) :
    (∑ v ∈ univ.filter (fun v => i ∉ P v), w v) ≤
      2*b + ∑ v ∈ (requestClass p.boundary i).image coreBoundaryInner, w v := by
  classical
  let V := univ.filter (fun v : S => c (.inl v)=i)
  let E := (requestClass p.boundary i).image coreBoundaryInner
  let M := univ.filter (fun v => i∉P v)
  have incl : M⊆(V∪E)∪A := by
    intro v hv
    by_cases h : v∈A
    · exact mem_union_right _ h
    · apply mem_union_left
      have omitColor := (mem_filter.mp hv).2
      rw [low v h] at omitColor
      simp only [innerPalette,boundaryPalette,mem_compl,not_not,mem_insert,boundaryIncidences,mem_image,mem_filter,mem_univ,true_and] at omitColor
      rcases omitColor with vcol|⟨e,ev,ec⟩
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,vcol.symm⟩)
      · exact mem_union_right _ (mem_image.mpr ⟨e,mem_requestClass.mpr ec,ev⟩)
  have h₀ : (∑ v ∈ M, w v) ≤ ∑ v ∈ (V∪E)∪A, w v :=
    sum_le_sum_of_subset_of_nonneg incl (fun x _ _ => nonneg x)
  have union_le (Y Z : Finset S) : (∑ v ∈ Y∪Z, w v) ≤ (∑ v ∈ Y,w v)+(∑ v ∈ Z,w v) := by
    have eq : (∑ v ∈ Y∪Z,w v)+(∑ v ∈ Y∩Z,w v) = (∑ v ∈ Y,w v)+(∑ v ∈ Z,w v) := sum_union_inter
    have h : 0 ≤ ∑ v ∈ Y∩Z,w v := sum_nonneg (fun v _ => nonneg v)
    linarith
  have empty : (∑ v ∈ A,w v) = 0 := sum_eq_zero (fun v hv => zero v hv)
  have size : (V.card : ℝ) ≤ 2 := by exact_mod_cast classes i
  have vert : (∑ v ∈ V,w v) ≤ 2*b := by
    have h := sum_le_sum (s := V) (g := fun _ => b) (fun v _ => weight v)
    simpa using h.trans (by simpa using mul_le_mul_of_nonneg_right size bp)
  have h₁ := union_le (V∪E) A
  have h₂ := union_le V E
  change (∑ v ∈ M,w v) ≤ 2*b+∑ v ∈ E,w v
  linarith

end Conformability.PhysicalBoundaryData
