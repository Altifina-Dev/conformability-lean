import Conformability.ExceptionalLabels
import Conformability.ForbiddenLabels
import Mathlib.Combinatorics.SimpleGraph.Copy

/-! Completing a prescribed-multiplicity shore coloring after allocating all exceptional labels. -/

namespace Conformability.ExceptionalLabels

open Finset SimpleGraph
open scoped Classical

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Every label used by an exceptional center takes all its prescribed positions
inside its own candidate set. The other positions are colored by Lemma 3.2.
The resulting proper shore coloring has exactly the original multiplicities. -/
theorem color_shore_with_candidates (X : Finset I) (candidate : I → Finset V) (m : I → ℕ)
    (B : V → Finset I) (k a b d g : ℕ) (total : ∑ i,m i=Fintype.card V)
    (mult : ∀ i, m i ≤ k) (row : ∀ v, ∑ i ∈ B v,m i ≤ a)
    (col : ∀ i, 0 < m i → (univ.filter (fun v => i ∈ B v)).card ≤ b) (degree : ∀ v, G.degree v ≤ d)
    (allowed : ∀ i ∈ X, ∀ v ∈ candidate i, i ∉ B v)
    (localBound : ∀ i ∈ X, ∀ v ∈ candidate i, (G.neighborFinset v ∩ candidate i).card ≤ g)
    (available : ∀ i ∈ X, (∑ j ∈ X,m j)+m i*g ≤ (candidate i).card)
    (room : (∑ i ∈ X,m i)+a+b+2*d*k < Fintype.card V) :
    ∃ c : G.Coloring I, (∀ i, (univ.filter (fun v => c v=i)).card=m i) ∧
      (∀ v, c v ∉ B v) ∧ ∀ i ∈ X, ∀ v, c v=i → v ∈ candidate i := by
  obtain ⟨pick,prop,dis⟩ := choose_disjoint_independent G X candidate m g localBound available
  let used := X.biUnion pick
  let R := usedᶜ
  let inc := Function.Embedding.subtype (fun v => v ∈ R)
  have size : used.card=∑ i ∈ X,m i := by
    rw [show used.card=∑ i ∈ X,(pick i).card from card_biUnion (fun i hi j hj ne => dis i hi j hj ne)]
    exact sum_congr rfl fun i hi => (prop i hi).2.1
  let μ (i : I) := if i ∈ X then 0 else m i
  have sm (i : I) : μ i ≤ m i := by dsimp [μ]; split <;> omega
  have sums : (∑ i, μ i) + used.card = Fintype.card V := by
    rw [size]
    have q : ∑ i, μ i = ∑ i ∈ Xᶜ,m i := by
      rw [← sum_add_sum_compl X]
      have zero : ∑ i ∈ X,μ i=0 := sum_eq_zero fun i hi => by simp [μ,hi]
      rw [zero,zero_add]
      exact sum_congr rfl fun i hi => by simp [μ,mem_compl.mp hi]
    rw [q,add_comm,sum_add_sum_compl,total]
  have complement : used.card+R.card=Fintype.card V := by simp [R]
  have colR (i : I) : (univ.filter (fun v : R => i ∈ B v.val)).card ≤ (univ.filter (fun v => i ∈ B v)).card := by
    rw [← card_map inc]
    apply card_le_card
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hv
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩
  let H : SimpleGraph R := G.comap inc
  let embedding : H.Copy G := ⟨⟨inc,fun h => h⟩,inc.injective⟩
  obtain ⟨c,count,safe⟩ := lemma_3_2 H (fun v : R => B v.val) μ k a b d
    (by rw [Fintype.card_coe]; omega) (fun i => (sm i).trans (mult i))
    (fun v => (sum_le_sum (fun i _ => sm i)).trans (row v.val))
    (fun i hi => (colR i).trans (col i (hi.trans_le (sm i))))
    (fun v => (embedding.degree_le v).trans (degree v.val))
    (by rw [Fintype.card_coe]; omega)
  have notSpecial (v : R) : c v ∉ X := by
    intro h
    have pos := card_pos.mpr (show (univ.filter (fun x => c x=c v)).Nonempty from
      ⟨v,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩)
    rw [count,show μ (c v)=0 by simp [μ,h]] at pos
    omega
  have existsOwner (v : V) (h : v ∈ used) : ∃ i ∈ X, v ∈ pick i := mem_biUnion.mp h
  let owner (v : V) (h : v ∈ used) := (existsOwner v h).choose
  have ownerSpec (v : V) (h : v ∈ used) : owner v h ∈ X ∧ v ∈ pick (owner v h) := (existsOwner v h).choose_spec
  have unique {v : V} (h : v ∈ used) {i : I} (hi : i ∈ X) (hv : v ∈ pick i) : owner v h=i := by
    by_contra ne
    exact Finset.disjoint_left.mp (dis _ (ownerSpec v h).1 i hi ne) (ownerSpec v h).2 hv
  let label (v : V) := if h : v ∈ used then owner v h else c ⟨v,mem_compl.mpr h⟩
  have isOwner {v : V} (h : v ∈ used) : label v=owner v h := dite_eq_left h
  have isFree {v : V} (h : v ∉ used) : label v=c ⟨v,mem_compl.mpr h⟩ := dite_eq_right h
  have proper (v w : V) (adj : G.Adj v w) : label v ≠ label w := by
    intro eq
    by_cases pv : v ∈ used <;> by_cases pw : w ∈ used
    · have h := ownerSpec v pv
      have hw := (ownerSpec w pw).2
      rw [isOwner pv,isOwner pw] at eq
      exact (prop _ h.1).2.2 v h.2 w (eq ▸ hw) adj
    · rw [isOwner pv,isFree pw] at eq
      exact notSpecial _ (eq ▸ (ownerSpec v pv).1)
    · rw [isFree pv,isOwner pw] at eq
      exact notSpecial _ (eq.symm ▸ (ownerSpec w pw).1)
    · exact c.valid (show H.Adj ⟨v,mem_compl.mpr pv⟩ ⟨w,mem_compl.mpr pw⟩ from adj)
        ((isFree pv).symm.trans (eq.trans (isFree pw)))
  refine ⟨Coloring.mk label (fun h => proper _ _ h),?_,?_,?_⟩
  · intro i
    change (univ.filter (fun v => label v=i)).card=m i
    by_cases hi : i ∈ X
    · have eq : univ.filter (fun v => label v=i)=pick i := by
        ext v
        simp only [mem_filter,mem_univ,true_and]
        constructor
        · intro eq
          by_cases h : v ∈ used
          · rw [isOwner h] at eq
            exact eq ▸ (ownerSpec v h).2
          · rw [isFree h] at eq
            exact (notSpecial _ (eq.symm ▸ hi)).elim
        · intro hv
          have h : v ∈ used := mem_biUnion.mpr ⟨i,hi,hv⟩
          exact (isOwner h).trans (unique h hi hv)
      rw [eq,(prop i hi).2.1]
    · have eq : univ.filter (fun v => label v=i)=(univ.filter (fun v : R => c v=i)).map inc := by
        ext v
        constructor
        · intro hv
          have eq := (mem_filter.mp hv).2
          have out : v ∉ used := by
            intro h
            rw [isOwner h] at eq
            exact hi (eq ▸ (ownerSpec v h).1)
          exact mem_map.mpr ⟨⟨v,mem_compl.mpr out⟩,mem_filter.mpr ⟨mem_univ _,(isFree out).symm.trans eq⟩,rfl⟩
        · intro hv
          obtain ⟨x,hx,rfl⟩ := mem_map.mp hv
          exact mem_filter.mpr ⟨mem_univ _,(isFree (mem_compl.mp x.property)).trans (mem_filter.mp hx).2⟩
      rw [eq,card_map,count]
      simp [μ,hi]
  · intro v
    change label v ∉ B v
    by_cases h : v ∈ used
    · rw [isOwner h]
      have x := ownerSpec v h
      exact allowed _ x.1 v ((prop _ x.1).1 x.2)
    · rw [isFree h]
      exact safe _
  · intro i hi v eq
    change label v=i at eq
    by_cases h : v ∈ used
    · rw [isOwner h] at eq
      exact (prop i hi).1 (eq ▸ (ownerSpec v h).2)
    · rw [isFree h] at eq
      exact (notSpecial _ (eq.symm ▸ hi)).elim

end Conformability.ExceptionalLabels
