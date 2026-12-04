import Conformability.FinishMarkedCore
import Conformability.OneCoreInstanceTransport
import Conformability.OneCoreBoundaryChoice
import Conformability.PhysicalBoundaryData

/-! Transporting physical boundary preparations and their residual palettes to the original graph. -/

namespace Conformability

open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev CoreOutside (S : Finset V) := {v : V // v ∉ S}

def coreSplitEquiv (S : Finset V) : ↥(S : Set V) ⊕ CoreOutside S ≃ V :=
  Equiv.sumCompl (fun v => v ∈ S)

abbrev coreSplitGraph (G : SimpleGraph V) (S : Finset V) := G.comap (coreSplitEquiv S)

theorem split_core_order (S : Finset V) : S.card + Fintype.card (CoreOutside S) = Fintype.card V := by
  rw [← Fintype.card_coe S]
  exact Fintype.card_sum.symm.trans (Fintype.card_congr (coreSplitEquiv S))

theorem split_core_cap (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (D : ℕ)
    (cap : ∀ v, G.degree v ≤ D) : ∀ v, (coreSplitGraph G S).degree v ≤ D := by
  let j : coreSplitGraph G S ≃g G := ⟨coreSplitEquiv S,Iff.rfl⟩
  intro v
  exact (j.degree_eq v).symm.trans_le (cap _)

theorem split_core_burdens (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (D : ℕ) :
    (∀ v : ↥(S : Set V), D-(shoreGraph (coreSplitGraph G S)).degree v = boundaryLoad G D S v.val) ∧
    (∀ x : CoreOutside S, (crossingAtOuter (coreSplitGraph G S) x).card = boundaryLoad G D S x.val) := by
  classical
  constructor
  · intro v
    rw [boundaryLoad,ite_eq_left (show v.val ∈ S from v.property)]
    apply congrArg (D-·)
    exact (core_degree_instance_eq (G.induce (S : Set V)) v).trans (degreeInto_induce G S v)
  · intro x
    rw [boundaryLoad,ite_eq_right x.property]
    have atX (e : CrossingAt (coreSplitGraph G S)) : e ∈ crossingAtOuter (coreSplitGraph G S) x ↔ e.val.2=x := by
      simp [crossingAtOuter]
    apply card_bij (fun e _ => e.val.1.val)
    · intro e he
      have eq : e.val.2=x := (atX _).mp he
      refine mem_filter.mpr ⟨e.val.1.property,?_⟩
      have ad := e.property.symm
      change G.Adj e.val.2.val e.val.1.val at ad
      rwa [eq] at ad
    · intro e he f hf eq
      exact Subtype.ext (Prod.ext (Subtype.ext eq) (((atX _).mp he).trans ((atX _).mp hf).symm))
    · intro v hv
      let s : ↥(S : Set V) := ⟨v,(mem_filter.mp hv).1⟩
      exact ⟨⟨(s,x),(mem_filter.mp hv).2.symm⟩,(atX _).mpr rfl,rfl⟩

private theorem remainder_size {Y : Type*} [Fintype Y] (A : Finset Y) :
    Fintype.card (StarRemainder A) + A.card = Fintype.card Y := by
  rw [Fintype.card_coe,card_compl]
  exact Nat.sub_add_cancel A.card_le_univ

/-- After an actual split-graph preparation has colored the boundary and
exterior, realize its remaining inner lists using walk density on the
original set W. Both side colorings give a total coloring of the original G. -/
theorem finish_split_core (b : ℝ) (bp : 0 < b) (ℓ : ℕ) (odd : Odd ℓ) (len : 3 ≤ ℓ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ,
    ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (W S : Finset V) (A : Finset ↥(S : Set V)) (D t : ℕ) (α γ : ℝ),
      γ ≤ ε → α ≤ 1/6 → α*(ℓ:ℝ)*2^ℓ ≤ b → Fintype.card V ≤ 2*D →
      ((S \ W ∪ (W \ S)).card:ℝ)+A.card ≤ α*D → 2*(t+A.card) ≤ D → D ≤ S.card → N ≤ D →
      (∀ s ∉ A, D-(shoreGraph (coreSplitGraph G S)).degree s ≤ t) →
      (∀ u v : W, b*(D:ℝ)^(ℓ-1) ≤ (((G.induce (W : Set V)).finsetWalkLength ℓ u v).card:ℝ)) →
      ∀ P : StarRemainder A → Finset (Fin (D+1)),
        (∀ v, (P v).card=(afterStars (shoreGraph (coreSplitGraph G S)) A).degree v) →
        (∀ i, Even ((univ.filter (fun v => i ∈ P v)).card)) →
        (∀ v, ((D+1-(P v).card:ℕ):ℝ) ≤ γ*D/100) →
        (∀ i, ((univ.filter (fun v => i ∉ P v)).card:ℝ) ≤ γ*D/100) →
        (ListEdgeColoring (afterStars (shoreGraph (coreSplitGraph G S)) A) P →
          Nonempty (TotalColoring (coreSplitGraph G S) (D+1))) → Nonempty (TotalColoring G (D+1)) := by
  obtain ⟨ε,ep,N,finish⟩ := finish_marked_core b bp ℓ odd len
  refine ⟨ε,ep,2*N,?_⟩
  intro V _ _ G _ W S A D t α γ eg small loss order close room large big low initial P rows even rm cm glue
  classical
  have size := remainder_size A
  have sz : Fintype.card ↥(S : Set V) = S.card := Fintype.card_coe S
  rw [sz] at size
  have nroom : D ≤ 2*Fintype.card (StarRemainder A) := by omega
  have spread : γ*D/100 ≤ ε*Fintype.card (StarRemainder A) := by
    have rr : (D:ℝ) ≤ 2*(Fintype.card (StarRemainder A):ℝ) := by exact_mod_cast nroom
    nlinarith [mul_le_mul_of_nonneg_right eg (Nat.cast_nonneg D),mul_le_mul_of_nonneg_left rr ep.le,
      mul_nonneg ep.le (Nat.cast_nonneg D)]
  obtain ⟨f⟩ := finish G W S A D t α small loss order close room (fun s hs =>
    (Nat.sub_le_sub_left (core_degree_instance_eq (G.induce (S : Set V)) s).le D).trans (low s hs))
    initial (by omega) P (fun v => (rows v).trans (core_degree_instance_eq _ v)) even
    (fun v => (rm v).trans spread) (fun i => (cm i).trans spread)
  obtain ⟨col⟩ := glue f
  let e := coreSplitEquiv S
  exact col.of_occurs ⟨e.symm.toEmbedding,fun {x y} h => by change G.Adj (e (e.symm x)) (e (e.symm y)); simpa using h⟩

end Conformability
