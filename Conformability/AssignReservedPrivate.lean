import Conformability.PrivateColorPositions

/-! Assign the last private incidences so the remaining palette columns are even. -/

namespace Conformability

open SimpleGraph Finset
open scoped Classical

private theorem dropped_count {V : Type*} [Fintype V] (f : V → Prop) [DecidablePred f] :
    (univ.filter (fun v => ¬f v)).card+(univ.filter f).card=Fintype.card V := by
  classical
  have eq : univ.filter (fun v => ¬f v)=(univ.filter f)ᶜ := by ext; simp
  rw [eq,card_compl]; exact Nat.sub_add_cancel (card_le_univ _)

private theorem forbidden_reserved_positions {V C : Type*} [Fintype V] (r : V → ℕ) (P : V → Finset C)
    (i : C) (b h : ℕ) (many : h ≤ (univ.filter (fun v => 0<r v)).card)
    (bad : (univ.filter (fun v => i ∉ P v)).card ≤ b) :
    (univ.filter (fun e : PrivatePositions r => i ∉ P e.1)).card + h ≤ Fintype.card (PrivatePositions r)+b := by
  classical
  let Z := univ.filter fun v => 0<r v
  let U := Z.filter fun v => i ∈ P v
  let B := univ.filter fun v => i ∉ P v
  have cover : Z ⊆ U ∪ B := by
    intro v hv; by_cases hv' : i ∈ P v
    · exact mem_union_left _ (mem_filter.mpr ⟨hv,hv'⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hv'⟩)
  let pick (v : U) : PrivatePositions r := ⟨v.val,⟨0,(mem_filter.mp (mem_filter.mp v.property).1).2⟩⟩
  let allowed := univ.filter (fun e : PrivatePositions r => i ∈ P e.1)
  have incl : Fintype.card ↥U ≤ Fintype.card ↥allowed := Fintype.card_le_of_injective
    (fun v : U => (⟨pick v,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp v.property).2⟩⟩ : ↥allowed))
    (fun _ _ h => Subtype.ext (congrArg (fun e : ↥allowed => e.val.1) h))
  rw [Fintype.card_coe,Fintype.card_coe] at incl
  have size := dropped_count (fun e : PrivatePositions r => i ∈ P e.1)
  have supply := (card_le_card cover).trans (card_union_le _ _)
  change h ≤ Z.card at many
  change B.card ≤ b at bad
  change _+allowed.card=_ at size
  omega

/-- Color the q reserved positions with multiplicity at most two per label.
There are enough different supporting vertices to avoid every existing
omission as well as collisions between positions in the same row. -/
theorem assign_reserved_private {V C : Type*} [Fintype V] [Fintype C] (P : V → Finset C)
    (r : V → ℕ) (a b h : ℕ) (size : (∑ v, r v)=Fintype.card C)
    (maxrow : ∀ v, r v ≤ a) (rm : ∀ v, Fintype.card C-(P v).card ≤ a)
    (cm : ∀ i, (univ.filter (fun v => i ∉ P v)).card ≤ b)
    (many : h ≤ (univ.filter (fun v => 0<r v)).card) (room : 6*a+b<h)
    (parity : (∑ i, (univ.filter (fun v => i ∈ P v)).card)%2=Fintype.card C%2) :
    ∃ Q : V → Finset C, (∀ v, Q v ⊆ P v) ∧ (∀ v, (Q v).card+r v=(P v).card) ∧
      (∀ i, Even ((univ.filter (fun v => i ∈ Q v)).card)) ∧ ∀ i, (univ.filter (fun v => i ∉ Q v)).card ≤ b+2 := by
  classical
  let n (i : C) := (univ.filter (fun v => i ∈ P v)).card
  obtain ⟨m,small,total,odd⟩ := private_parity_multiplicities n parity
  have qsize : Fintype.card (PrivatePositions r)=Fintype.card C := (private_position_count r).trans size
  let q := Fintype.card C
  have hq : h ≤ q+b := by
    have supp := sum_le_sum (s := (univ : Finset V)) (fun v _ => (show (if 0<r v then 1 else 0) ≤ r v by split <;> omega))
    rw [←card_filter,size] at supp
    dsimp [q]; omega
  obtain ⟨f,uses,legal⟩ := lemma_3_2 (privateConflicts r) (fun e => (P e.1)ᶜ) m 2 (2*a) (q+b-h) a
    (total.trans qsize.symm) small (by
      intro e
      have count := sum_le_sum (s := (P e.1)ᶜ) (fun i _ => small i)
      simp only [sum_const,nsmul_eq_mul,card_compl] at count
      apply count.trans
      exact (Nat.mul_le_mul_right 2 (rm e.1)).trans_eq (Nat.mul_comm _ _) ) (by
      intro i _
      have bound := forbidden_reserved_positions r P i b h many (cm i)
      simp only [mem_compl]
      rw [qsize] at bound
      dsimp [q]
      omega) (fun e => (private_conflict_degree r e).trans (maxrow _)) (by rw [qsize]; dsimp [q] at *; omega)
  obtain ⟨Q,sub,rows,col⟩ := remove_private_colors P r f (fun e => by simpa only [mem_compl,not_not] using legal e)
  refine ⟨Q,sub,rows,?_,?_⟩
  · intro i
    have used : (requestClass (fun e => f e) i).card=m i := by
      exact (congrArg Finset.card (filter_congr_decidable _ _ _)).trans (uses i)
    have count := col i
    change _+_=n i at count
    rw [Nat.even_iff]
    have := odd i
    omega
  · intro i
    have a₀ := dropped_count (fun v => i ∈ Q v)
    have b₀ := dropped_count (fun v => i ∈ P v)
    have count := col i
    have used : (requestClass (fun e => f e) i).card=m i := (congrArg Finset.card (filter_congr_decidable _ _ _)).trans (uses i)
    have := small i
    have := cm i
    omega

end Conformability
