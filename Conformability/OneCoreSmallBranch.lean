import Conformability.OneCoreSurvivors
import Conformability.OddOneCoreCompletion
import Conformability.EvenAdmissibleRobustCore
import Conformability.OneCoreBoundaryChoice
import Conformability.OneCoreInstanceTransport

/-! Completing the entire small-deficiency branch of §5.5 on the original vertex set. -/

namespace Conformability

open Finset SimpleGraph
open scoped Classical

private theorem outside_card {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) :
    Fintype.card ↥S + Fintype.card {v : V // v ∉ S} = Fintype.card V :=
  Fintype.card_sum.symm.trans (Fintype.card_congr (Equiv.sumCompl (fun v => v ∈ S)))

set_option maxHeartbeats 1800000 in
/-- Every small-deficiency core obtained in Steps 1 and 2, of either parity,
extends to a total coloring of the original graph. -/
theorem small_one_core (b γ : ℝ) (pos : 0 < b) (pos' : 0 < γ) (small : γ < 1)
    (ℓ : ℕ) (oddℓ : Odd ℓ) (len : 3 ≤ ℓ) :
    ∃ D₀ : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V], ∀ D ≥ D₀, ∀ (G : SimpleGraph V) [DecidableRel G.Adj]
      (S W : Finset V) (α : ℝ),
      Admissible G D → (∀ v, G.degree v ≤ D) → Fintype.card V + 1 ≤ 2*D →
      D+4 ≤ S.card → ((Fintype.card V-S.card:ℕ):ℝ) ≤ (1-γ)*D →
      deficiency (G.induce (S : Set V)) D ≤ boundaryParityTarget D S.card →
      (deficiency (G.induce (S : Set V)) D < boundaryParityTarget D S.card ∨
        ∀ v, 2*boundaryLoad G D S v ≤ D) →
      α ≤ 1/6 → α*(ℓ:ℝ)*2^ℓ ≤ b → ((S \ W ∪ (W \ S)).card:ℝ)+D.sqrt ≤ α*D →
      4*D.sqrt ≤ D →
      (∀ u v : W, b*(D:ℝ)^(ℓ-1) ≤ (((G.induce (W : Set V)).finsetWalkLength ℓ u v).card:ℝ)) →
      Nonempty (TotalColoring G (D+1)) := by
  have odd' : Odd (ℓ+2) := oddℓ.add_even (by decide)
  obtain ⟨N,oddCase⟩ := odd_core_total_of_walks (b/32) (by positivity) (ℓ+2) odd' (by omega)
  obtain ⟨N',evenCase⟩ := even_admissible_core_total (b/2^(ℓ+6)) γ (by positivity) pos' small (ℓ+2) odd' (by omega)
  refine ⟨max N N',?_⟩
  intro V _ _ D big G _ S W α adm cap order large extGap budget light smallα loss close room original
  classical
  let T := {v : V // v ∉ S}
  let e : ↥(S : Set V) ⊕ T ≃ V := Equiv.sumCompl (fun v => v ∈ S)
  let K := G.comap e
  let j : K ≃g G := ⟨e,Iff.rfl⟩
  have back : Occurs G K := ⟨e.symm.toEmbedding,fun {x y} h => by simpa [K] using h⟩
  have ak : Admissible K D := by
    rcases adm with ⟨conf,exclude⟩
    constructor
    · intro m H _ h d
      obtain ⟨i,hi⟩ := h
      exact conf _ _ ⟨i.trans e.toEmbedding,fun {_ _} hx => hi hx⟩ d
    · intro even a z az h
      obtain ⟨i,hi⟩ := h
      exact exclude even a z az ⟨i.trans e.toEmbedding,fun {_ _} hx => hi hx⟩
  have capK (v : ↥(S : Set V) ⊕ T) : K.degree v ≤ D := (j.degree_eq v).symm.trans_le (cap (e v))
  have total : Fintype.card ↥(S : Set V) + Fintype.card T = Fintype.card V := outside_card S
  have sz : Fintype.card ↥(S : Set V) = S.card := Fintype.card_coe S
  have ordK : Fintype.card ↥(S : Set V) + Fintype.card T + 1 ≤ 2*D := by omega
  let H := G.induce (S : Set V)
  have qsize : S.card ≤ Fintype.card V := S.card_le_univ
  have budgetD : deficiency H D ≤ D := by
    unfold boundaryParityTarget at budget
    change deficiency H D ≤ _ at budget
    split at budget <;> omega
  obtain ⟨res,high⟩ := remainingCore_walk_supply G S W D ℓ b α len pos.le smallα loss
    (by omega) close room budgetD original
  have doneK : Nonempty (TotalColoring K (D+1)) := by
    by_cases odd : Odd S.card
    · have target : boundaryParityTarget D S.card = S.card-(D+1) := by
        simp [boundaryParityTarget,Nat.odd_iff.mp odd]
      apply oddCase D (by omega) K ak (fun v => (core_degree_instance_eq K v).trans_le (capK v)) ordK (sz ▸ odd)
      · rw [sz]; rw [target] at budget
        change deficiency H D ≤ _ at budget
        have fit : D+1+deficiency H D ≤ S.card := by omega
        exact (Nat.add_le_add_left (core_deficiency_instance_eq H D).le (D+1)).trans fit
      · intro x y hx hy
        have count := high x y ((Nat.sub_le_sub_left (core_degree_instance_eq H x).le D).trans hx)
          ((Nat.sub_le_sub_left (core_degree_instance_eq H y).le D).trans hy)
        rw [show ℓ+2-1=ℓ+1 by omega]
        exact count.trans (Nat.cast_le.mpr (core_walk_instance_eq H (ℓ+2) x y).le)
    · have even := Nat.not_odd_iff_even.mp odd
      have target : boundaryParityTarget D S.card = 2*(D+1)-S.card := by
        simp [boundaryParityTarget,Nat.even_iff.mp even]
      rw [target] at budget light
      apply evenCase D (by omega) K ak capK ordK (by omega) (sz ▸ even)
      · rw [sz]; change deficiency H D ≤ _ at budget
        change S.card+deficiency H D ≤ _
        omega
      · rcases light with slack | lim
        · left; rw [sz]; change deficiency H D < _ at slack
          change S.card+deficiency H D < _
          omega
        · right; intro x
          have h := lim x.val
          simp only [boundaryLoad,ite_eq_right x.property] at h
          have count : (univ.filter (fun s : S => K.Adj (.inr x) (.inl s))).card = degreeInto G S x.val := by
            apply card_bij (fun s _ => s.val)
            · intro s hs; exact mem_filter.mpr ⟨s.property,(mem_filter.mp hs).2⟩
            · intro _ _ _ _ eq; exact Subtype.ext eq
            · intro v hv; exact ⟨⟨v,(mem_filter.mp hv).1⟩,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2⟩,rfl⟩
          have c' := (Nat.mul_le_mul_left 2 count.le).trans h
          exact (Nat.mul_le_mul_left 2 (congrArg Finset.card (filter_congr_decidable _ _ _)).le).trans c'
      · have out : Fintype.card T = Fintype.card V-S.card := by omega
        rwa [out]
      · dsimp only
        rw [show ℓ+2-1=ℓ+1 by omega]
        exact core_residual_density_align H D (ℓ+2) (ℓ+1) _ res
  obtain ⟨f⟩ := doneK
  exact f.of_occurs back

end Conformability
