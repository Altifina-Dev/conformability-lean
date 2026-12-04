import Conformability.NearShoreGroups
import Conformability.SmallInnerMove
import Conformability.PhysicalRareOdd
import Conformability.PhysicalRareEven

namespace Conformability
open SimpleGraph Finset
open scoped Classical
private theorem rare_filter_count {V : Type*} (p : V → Prop) (s : Finset V) (d e : DecidablePred p) :
    (@Finset.filter V p d s).card=(@Finset.filter V p e s).card := by
  cases Subsingleton.elim d e
  rfl

def shoreImbalance (D s : ℕ) := (s-(D+1))+(D+1-s)

abbrev shoreParityCount := shoreParityDemand

/-- All rare inner color names belong to pairs above size Δ+1 and to
empty classes at or below it. The prescribed pairs avoid their bans. -/
theorem ordinary_shore_parity_groups {S : Type*} [Fintype S] [Nonempty S] (J : SimpleGraph S) [DecidableRel J.Adj]
    (D : ℕ) (Z : Finset S) (W : Finset (Fin (D+1))) (ban : S → Finset (Fin (D+1)))
    (size : W.card=shoreImbalance D (Fintype.card S)) (small : 24*W.card≤D)
    (cap : ∀ v, J.degree v≤D) (high : ∀ v∈Z, J.degree v+Z.card≤D) (inner : ∀ v, 2*(D-J.degree v)≤D)
    (free : D+1<Fintype.card S → ∀ i∈W, (univ.filter (fun v => i∈ban v)).card≤min W.card 2) :
    ∃ P E : Finset (Fin (D+1)), P∪E=W ∧ P.card+E.card=W.card ∧ Nonempty (PrescribedShoreGroups J Z P E ban) := by
  classical
  by_cases large : D+1<Fintype.card S
  · have eqn : Fintype.card S=D+1+W.card := by unfold shoreImbalance at size;omega
    have candidates := reduced_nonedge_candidates J Z D W.card eqn (by omega) small cap high inner
    refine ⟨W,∅,union_empty W,by simp,?_⟩
    exact prescribed_shore_groups J Z W ∅ ban (disjoint_empty_right W) _ candidates
      (fun i hi => Nat.add_le_add_left ((rare_filter_count _ _ _ _).trans_le (free large i hi)) W.card) (by simp [eqn])
  · have eqn : Fintype.card S+W.card=D+1 := by unfold shoreImbalance at size;omega
    have emptyMatching : HasMatchingOfSize (reducedComplement J Z) 0 :=
      ⟨⟨fun v => Fin.elim0 v.1,fun v => Fin.elim0 v.1⟩,fun i => Fin.elim0 i⟩
    refine ⟨∅,W,empty_union W,by simp,?_⟩
    exact prescribed_shore_groups J Z ∅ W ban (disjoint_empty_left W) 0 emptyMatching
      (fun _ hi => False.elim (notMem_empty _ hi)) (by simpa only [card_empty,Nat.add_zero,Fintype.card_fin] using eqn)

/-- Prescribing exactly the nonsingleton names gives the global parity
required by the boundary coloring, including empty classes. -/
theorem physical_shore_group_parity {S X : Type*} [Fintype S] [Fintype X] {G : SimpleGraph (S⊕X)}
    [DecidableRel G.Adj] {D h : ℕ} {A : Finset S} {B : Finset X} {O : Finset (Fin (D+1))}
    (p : PhysicalBoundaryData G D A B O h) (P E : Finset (Fin (D+1))) (s : ℕ)
    (names : ∀ i, i∈P∪E ↔ (if s%2=1 then i∈O else i∉O)) (i : Fin (D+1)) :
    ((if i∈P then 2 else if i∈E then 0 else 1)+(requestClass p.boundary i).card)%2=s%2 := by
  have name := names i
  have par := p.parity i
  by_cases o : s%2=1 <;> by_cases ip : i∈P <;> by_cases ie : i∈E <;> by_cases io : i∈O <;>
    simp only [mem_union,o,ip,ie,io,ite_true,ite_false,or_true,or_false,not_true,not_false_eq_true,
      iff_true,iff_false] at name par ⊢ <;> omega

end Conformability
