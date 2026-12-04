import Conformability.SmallTwoCoreTheorem
import Conformability.CompletionStatements

namespace Conformability.CrossingSelection
open SimpleGraph Finset
open scoped Classical

/-- Convert the real tolerance in Theorem 2.4 to a single integer error
for the two core sizes and both internal minimum degrees. -/
theorem integer_two_core_error (η : ℝ) (pos : 0<η) :
    ∃ ζ : ℝ, 0<ζ ∧ ∃ N : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ), N≤D → ∀ A B : Finset V,
      |(A.card:ℝ)-D|≤ζ*D → |(B.card:ℝ)-D|≤ζ*D →
      (1-ζ)*D≤((G.induce (A : Set V)).minDegree:ℝ) →
      (1-ζ)*D≤((G.induce (B : Set V)).minDegree:ℝ) →
      ∃ a : ℕ, (a+1:ℝ)≤η*D ∧ D≤A.card+a ∧ D≤B.card+a ∧
        (∀ v∈A, D≤degreeInto G A v+a) ∧ (∀ v∈B, D≤degreeInto G B v+a) := by
  let ζ := η/2
  have zp : 0<ζ := by dsimp [ζ];positivity
  refine ⟨ζ,zp,⌈2/ζ⌉₊,?_⟩
  intro V _ _ G _ D big A B ca cb da db
  let a := ⌈ζ*D⌉₊
  have lo : ζ*D≤(a:ℝ) := Nat.le_ceil _
  have hi : (a:ℝ)<ζ*D+1 := Nat.ceil_lt_add_one (mul_nonneg zp.le (Nat.cast_nonneg D))
  have floor : 2/ζ≤(D:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast big)
  have two := (div_le_iff₀ zp).mp floor
  have density (W : Finset V) (den : (1-ζ)*D≤((G.induce (W : Set V)).minDegree:ℝ)) (v) (hv : v∈W) :
      D≤degreeInto G W v+a := by
    have low := (G.induce (W : Set V)).minDegree_le_degree (⟨v,hv⟩ : W)
    rw [degreeInto_induce] at low
    have realLow : ((G.induce (W : Set V)).minDegree:ℝ)≤degreeInto G W v := by exact_mod_cast low
    exact_mod_cast (show (D:ℝ)≤degreeInto G W v+a by nlinarith only [lo,den,realLow])
  refine ⟨a,?_,?_,?_,density A da,density B db⟩
  · dsimp [ζ] at *;nlinarith only [hi,two]
  · have := (abs_le.mp ca).1;exact_mod_cast (show (D:ℝ)≤A.card+a by linarith)
  · have := (abs_le.mp cb).1;exact_mod_cast (show (D:ℝ)≤B.card+a by linarith)

/-- The small-deficiency alternative of Theorem 2.4 in its original real
tolerance and order quantifiers. -/
theorem small_two_core_consequence :
    ∃ η : ℝ, 0<η ∧ ∃ N : ℕ, ∀ {n : ℕ}, N≤n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      let D := G.maxDegree
      ∀ S A B : Finset (Fin n), n+1≤2*D → Admissible G D → Disjoint A B → A∪B⊆S →
      |(A.card:ℝ)-D|≤η*D → |(B.card:ℝ)-D|≤η*D →
      (1-η)*D≤((G.induce (A : Set _)).minDegree:ℝ) →
      (1-η)*D≤((G.induce (B : Set _)).minDegree:ℝ) →
      deficiency (G.induce (S : Set _)) D<D → Nonempty (TotalColoring G (D+1)) := by
  obtain ⟨β,pos,N₁,small⟩ := small_two_core_theorem
  obtain ⟨η,eta,N₂,convert⟩ := integer_two_core_error β pos
  refine ⟨η,eta,2*max N₁ N₂,?_⟩
  intro n big G _ D S A B order ad dis inc ca cb da db deficient
  obtain ⟨a,fit,la,lb,left,right⟩ := convert G D (by omega) A B ca cb da db
  exact small G D a (by omega) fit ad (fun v => G.degree_le_maxDegree v) (by rwa [Fintype.card_fin])
    A B S dis inc deficient la lb left right

end Conformability.CrossingSelection
