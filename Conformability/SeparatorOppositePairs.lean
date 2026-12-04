import Conformability.TerminalDeficiency
import Conformability.TwoShoreCount

namespace Conformability
open SimpleGraph Finset
open scoped Classical
open private cls sz from Conformability.SeparatorSwap
open private symmetric_links from Conformability.TwoShoreCount

private theorem selected_opposites {V : Type*} [Fintype V] (A B H : Finset V)
    (dis : Disjoint A B) (sub : H ⊆ A ∪ B) :
    ∃ (L R U : Finset V) (m : ℕ), L ⊆ A ∧ R ⊆ B ∧ U ⊆ H ∧ Disjoint U (L ∪ R) ∧
      L.card=m ∧ R.card=m ∧ U.card+m=H.card ∧
      min (min H.card ((A ∪ B) \ H).card) (min A.card B.card) ≤ m := by
  classical
  let LA := H ∩ A
  let LB := H ∩ B
  let RA := A \ H
  let RB := B \ H
  let p := min LA.card RB.card
  let q := min LB.card RA.card
  obtain ⟨P,hP,p₁⟩ := exists_subset_card_eq (show p≤LA.card from min_le_left ..)
  obtain ⟨Q,hQ,p₂⟩ := exists_subset_card_eq (show p≤RB.card from min_le_right ..)
  obtain ⟨C,hC,q₁⟩ := exists_subset_card_eq (show q≤LB.card from min_le_left ..)
  obtain ⟨E,hE,q₂⟩ := exists_subset_card_eq (show q≤RA.card from min_le_right ..)
  have lh : LA ∪ LB=H := by rw [←inter_union_distrib_left,inter_eq_left.mpr sub]
  have ldis : Disjoint LA LB := dis.mono inter_subset_right inter_subset_right
  have rdis : Disjoint RA RB := dis.mono sdiff_subset sdiff_subset
  have d₁ : Disjoint P E := Finset.disjoint_left.mpr fun _ hp he => (mem_sdiff.mp (hE he)).2 (mem_inter.mp (hP hp)).1
  have d₂ : Disjoint Q C := Finset.disjoint_left.mpr fun _ hq hc => (mem_sdiff.mp (hQ hq)).2 (mem_inter.mp (hC hc)).1
  have pc := ldis.mono hP hC
  have ph : P ∪ C ⊆ H := union_subset (hP.trans inter_subset_left) (hC.trans inter_subset_left)
  refine ⟨P∪E,Q∪C,H \ (P ∪ C),p+q,union_subset (hP.trans inter_subset_right) (hE.trans sdiff_subset),
    union_subset (hQ.trans sdiff_subset) (hC.trans inter_subset_right),sdiff_subset,?_,?_,?_,?_,?_⟩
  · apply Finset.disjoint_left.mpr
    intro w hw hz
    obtain ⟨wh,notpc⟩ := mem_sdiff.mp hw
    rcases mem_union.mp hz with e|e <;> rcases mem_union.mp e with f|f
    · exact notpc (mem_union_left _ f)
    · exact (mem_sdiff.mp (hE f)).2 wh
    · exact (mem_sdiff.mp (hQ f)).2 wh
    · exact notpc (mem_union_right _ f)
  · rw [card_union_of_disjoint d₁,p₁,q₂]
  · rw [card_union_of_disjoint d₂,p₂,q₁]
  · have rem := card_sdiff_add_card_eq_card ph
    rwa [card_union_of_disjoint pc,p₁,q₁] at rem
  · have ha := card_sdiff_add_card_inter A H
    have hb := card_sdiff_add_card_inter B H
    rw [inter_comm A H] at ha
    rw [inter_comm B H] at hb
    change RA.card+LA.card=A.card at ha
    change RB.card+LB.card=B.card at hb
    have good := card_union_of_disjoint ldis
    rw [lh] at good
    have sum := card_union_of_disjoint rdis
    have eq : RA∪RB=(A∪B)\H := by ext w;simp [RA,RB,or_and_right]
    rw [eq] at sum
    dsimp [p,q];omega

/-- Count source neighbors of the good vertices and the further incidences
forced by opposite-shore pairs. The separator may contain vertices outside
the independent class. -/
theorem separator_shore_charge {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D : ℕ} (c : G.Coloring (Fin (D+1))) (i : Fin (D+1)) (A B S H : Finset V)
    (is : Disjoint (cls c i) S) (ab : Disjoint A B) (cover : A∪B=(cls c i∪S)ᶜ)
    (anti : ∀ a ∈ A, ∀ b ∈ B, ¬G.Adj a b)
    (sub : H ⊆ A∪B) (good : ∀ v ∈ H, sz c i≤(classNeighbors c v i).card+1)
    (pos : 1≤sz c i) (cap : ∀ v, G.degree v≤D) (Γ : ℕ) (order : Fintype.card V+Γ=2*D) :
    (sz c i-1)*H.card+(S.card+Γ+3)*min (min H.card ((A∪B)\H).card) (min A.card B.card)
      ≤ (sz c i+S.card)*D+deficiency G D := by
  classical
  let I := cls c i
  let Z := I∪S
  let N (v : V) := (G.neighborFinset v ∩ Z).card
  let r (v : V) := D-G.degree v
  obtain ⟨L,R,U,m,l,rsub,u,d₁,lc,rc,size,lower⟩ := selected_opposites A B H ab sub
  have lr := ab.mono l rsub
  have zsize : Z.card=I.card+S.card := card_union_of_disjoint is
  have nsize : A.card+B.card+Z.card=Fintype.card V := by
    rw [←card_union_of_disjoint ab,cover,card_compl]
    exact Nat.sub_add_cancel (card_le_univ Z)
  have row (T T' : Finset V) (cov : T∪T'=Zᶜ) (an : ∀ v ∈ T, ∀ w ∈ T', ¬G.Adj v w)
      (v : V) (vt : v∈T) : D+1≤T.card+N v+r v := by
    have cont : G.neighborFinset v ⊆ T.erase v ∪ (G.neighborFinset v∩Z) := by
      intro w hw
      by_cases wz : w∈Z
      · exact mem_union_right _ (mem_inter.mpr ⟨hw,wz⟩)
      have wab : w∈T∪T' := cov ▸ mem_compl.mpr wz
      have adj := (G.mem_neighborFinset _ _).mp hw
      exact mem_union_left _ (mem_erase.mpr ⟨adj.ne.symm,(mem_union.mp wab).resolve_right (fun h => an v vt w h adj)⟩)
    have h := (card_le_card cont).trans (card_union_le _ _)
    rw [card_neighborFinset_eq_degree] at h
    have e := card_erase_add_one vt
    have := cap v
    dsimp [N,r];omega
  have rl := sum_le_sum (s:=L) (fun v hv => row A B cover anti v (l hv))
  have rr := sum_le_sum (s:=R) (fun v hv => row B A (by rwa [union_comm]) (fun x hx y hy e => anti y hy x hx e.symm) v (rsub hv))
  simp only [sum_const,Nat.nsmul_eq_mul,sum_add_distrib,lc,rc] at rl rr
  have left := sum_le_sum (s:=U) (fun v hv => (show I.card-1≤N v by
    have src := good v (u hv)
    have inc : classNeighbors c v i ⊆ G.neighborFinset v∩Z := fun w h =>
      mem_inter.mpr ⟨(mem_filter.mp h).1,mem_union_left _ (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩)⟩
    have := card_le_card inc
    change I.card≤_+1 at src;dsimp [N];omega))
  simp only [sum_const,Nat.nsmul_eq_mul] at left
  have hits : (∑ v ∈ U, N v)+((∑ v ∈ L, N v)+(∑ v ∈ R, N v)) ≤ Z.card*D := by
    rw [←sum_union lr,←sum_union d₁]
    apply (sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _).trans
    change ShoreCount.links G univ Z ≤ Z.card*D
    rw [symmetric_links]
    unfold ShoreCount.links
    simpa using sum_le_sum (s:=Z) (fun v _ => cap v)
  have losses : (∑ v ∈ L, r v)+(∑ v ∈ R, r v) ≤ deficiency G D := by
    rw [←sum_union lr]
    exact sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  have more := Nat.mul_le_mul_left (S.card+Γ+3) lower
  have pred : I.card-1+1=I.card := Nat.sub_add_cancel pos
  change (I.card-1)*H.card+_≤(I.card+S.card)*D+_
  nlinarith only [rl,rr,left,hits,losses,size,nsize,zsize,order,pred,more]
end Conformability
