import Conformability.BipartiteAuxiliary
import Conformability.MeasuredAllocation

/-! The exact signed spectrum of physical edge sets in the rigid case of §6. -/

namespace Conformability.BipartiteAuxiliary

open Finset SimpleGraph ExceptionalEdges
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem rigid_edge_even (A U : Finset V) (D : ℕ)
    (isolated : ∀ x ∈ U, ∀ y ∉ U, ¬ G.Adj x y) (full : ∀ x ∉ U, G.degree x=D)
    (e : Sym2 (Vertex G D)) (he : e ∈ (graph G A U D).edgeSet) :
    Even (signedEdge (sign G A U D) e) := by
  obtain ⟨⟨a,b⟩,rfl⟩ := Sym2.mk_surjective e
  change (graph G A U D).Adj a b at he
  have leaf (p : Leaf G D) : p.1 ∈ U := by
    by_contra no
    have := p.2.isLt
    have := full p.1 no
    omega
  rcases a with x|z|p <;> rcases b with y|t|q
  · have xy : G.Adj x y := he.1
    by_cases c₁ : x ∈ U <;> by_cases c₂ : y ∈ U
    · simp [signedEdge,sign,c₁,c₂]
    · exact (isolated x c₁ y c₂ xy).elim
    · exact (isolated y c₂ x c₁ xy.symm).elim
    · by_cases s₁ : x ∈ A <;> by_cases s₂ : y ∈ A <;> simp [signedEdge,sign,c₁,c₂,s₁,s₂]
  · have hx : x ∈ U := he
    simp [signedEdge,sign,hx]
  · have id : q.1=x := he
    have hx : x ∈ U := id ▸ leaf q
    simp [signedEdge,sign,hx]
  · have hy : y ∈ U := he
    simp [signedEdge,sign,hy]
  · exact he.elim
  · exact he.elim
  · have id : p.1=y := he
    have hy : y ∈ U := id ▸ leaf p
    simp [signedEdge,sign,hy]
  · exact he.elim
  · exact he.elim

end Conformability.BipartiteAuxiliary

namespace Conformability.ExceptionalEdges

open Finset SimpleGraph SignedAllocation
open scoped Classical
open private value_at_exceptional from Conformability.ExceptionalEdges

variable {V : Type*} [Fintype V] [DecidableEq V] (J : SimpleGraph V) [DecidableRel J.Adj]

/-- Every admissible center quota leaves exactly the same interval of even
weights when each physical edge has even weight. -/
theorem even_edge_spectrum (U : Finset V) (S : Finset (Sym2 V)) (chosen : S ⊆ inner J U)
    (sign : V → ℤ) (bounds : ∀ v, -1 ≤ sign v ∧ sign v ≤ 1) (zeroU : ∀ u ∈ U, sign u=0)
    (q k : ℕ) (degree : ∀ u ∈ U, J.degree u=q) (cap₁ : U.card ≤ k) (cap₂ : k+U.card ≤ q)
    (neutral : ∀ u ∈ U, ∃ e ∈ free J U u, signedEdge sign e=0)
    (even : ∀ e ∈ J.edgeSet, Even (signedEdge sign e)) (w : ℤ) :
    (∃ F ⊆ J.edgeFinset, F ∩ inner J U = S ∧ (∀ u ∈ U, (J.incidenceFinset u ∩ F).card=k) ∧
      (∑ e ∈ F, signedEdge sign e)=w) ↔
      -2*((bucket J U sign (-2)).card:ℤ) ≤ w ∧ w ≤ 2*((bucket J U sign 2).card:ℤ) ∧ Even w := by
  let st := exceptionalStar J U S chosen sign bounds zeroU q k degree cap₁ cap₂ neutral
  have no (T : Finset (Sym2 V)) (sub : T ⊆ J.edgeFinset) (a : ℤ) (odd : a=-1 ∨ a=1) :
      T.filter (fun e => signedEdge sign e=a) = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro e he eq
    obtain ⟨z,hz⟩ := even e (J.mem_edgeFinset.mp (sub he))
    omega
  have ends (u : U) : (st u).lower=0 ∧ (st u).upper=0 := by
    have sub : free J U u.val ⊆ J.edgeFinset := sdiff_subset.trans (J.incidenceFinset_subset u.val)
    have neg : (st u).neg=∅ := no _ sub _ (Or.inl rfl)
    have pos : (st u).pos=∅ := no _ sub _ (Or.inr rfl)
    have room := (st u).room
    simp only [neg,pos,card_empty,zero_add,add_zero] at room
    simp only [Star.lower,Star.upper,neg,pos,card_empty,Int.natCast_zero]
    omega
  have neg : bucket J U sign (-1)=∅ := no _ (filter_subset _ _) _ (Or.inl rfl)
  have pos : bucket J U sign 1=∅ := no _ (filter_subset _ _) _ (Or.inr rfl)
  have lower : (∑ u : U,(st u).lower)=0 := sum_eq_zero fun u _ => (ends u).1
  have upper : (∑ u : U,(st u).upper)=0 := sum_eq_zero fun u _ => (ends u).2
  constructor
  · rintro ⟨F,sub,fixed,deg,rfl⟩
    have hl := bounds_of_allocation J U S chosen sign bounds zeroU q k degree cap₁ cap₂ neutral F sub fixed deg
    change (∑ u : U,(st u).lower)-_ -_ ≤ _ ∧ _ ≤ (∑ u : U,(st u).upper)+_+_ at hl
    simp only [lower,upper,neg,pos,card_empty,Int.natCast_zero,zero_add,sub_zero,zero_sub] at hl
    obtain ⟨lh,uh⟩ := hl
    refine ⟨by omega,uh,?_⟩
    refine ⟨∑ e ∈ F, signedEdge sign e / 2,?_⟩
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro e he
    obtain ⟨z,hz⟩ := even e (J.mem_edgeFinset.mp (sub he))
    omega
  · rintro ⟨lh,uh,⟨h,hh⟩⟩
    apply allocate_signed_edges J U S chosen sign bounds zeroU q k degree cap₁ cap₂ neutral
    change (∑ u : U,(st u).lower)-_ -_ ≤ _ ∧ _ ≤ (∑ u : U,(st u).upper)+_+_ ∧
      ((∑ u : U,(st u).lower)-(bucket J U sign (-1)).card <
        (∑ u : U,(st u).upper)+(bucket J U sign 1).card ∨
        (w-((∑ u : U,(st u).lower)-(bucket J U sign (-1)).card))%2=0)
    simp only [lower,upper,neg,pos,card_empty,Int.natCast_zero,zero_add,sub_zero,zero_sub]
    omega

end Conformability.ExceptionalEdges
