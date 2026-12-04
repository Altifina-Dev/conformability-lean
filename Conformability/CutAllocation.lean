import Conformability.FlexibleCutAllocation
import Conformability.RigidComponent
import Conformability.RigidEdgeSpectrum
import Conformability.RigidQuotaChoice

/-! The two-color-family assignment in §6, including the reserved-pair alternative. -/

namespace Conformability.BipartiteAuxiliary

open Finset SimpleGraph ExceptionalEdges
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A maximum cut meeting the numerical §6 Step 3 bounds admits an actual edge
assignment. The even-component conformability hypothesis supplies the independent
crossing pair when both ordinary shores have odd size. -/
theorem cut_allocation (A U : Finset V) (D k c m t l : ℕ) (cap : ∀ v, G.degree v ≤ D)
    (best : ∀ S, edgeCutSize G S ≤ edgeCutSize G A)
    (pos : 1 ≤ c) (part₁ : A.card+1 = D+c) (part₂ : Aᶜ.card+c = D)
    (missing : edgeCutSize G A+m=A.card*Aᶜ.card) (half : 2*k ≤ D+1)
    (lower : U.card < l) (initial : l < k) (upper : k < D+1-l)
    (margin : 6*U.card+1 < k-c) (enough : k-c ≤ m)
    (inside : ∀ x ∈ U, ((G.neighborFinset x).filter (fun v => x ∈ A ↔ v ∈ A)).card ≤ k)
    (ht : 2*t ≤ D) (high : ∀ u ∈ U, t < D-(crossNeighbors G A u).card)
    (room : (D+1)*U.card ≤ l*(t+1))
    (largeA : 1 < (A \ U).card) (largeB : 1 < (Aᶜ \ U).card)
    (conform : ∀ C : G.ConnectedComponent, Even (Fintype.card C) →
      C.toSimpleGraph.IsRegularOfDegree D → Conformable C.toSimpleGraph D) :
    let J := graph G A U D
    let C := exceptional G U D
    let d := ((A \ U).card:ℤ)-(Aᶜ \ U).card
    ∃ j p : ℕ, l ≤ j ∧ j ≤ D+1-l ∧ p ≤ 1 ∧
      (p=1 → ((0 ≤ d ∧ j=l) ∨ (d<0 ∧ j=D+1-l)) ∧
        Even d ∧ (∀ x ∈ U, ∀ y ∉ U, ¬G.Adj x y) ∧ (∀ y ∉ U, G.degree y=D) ∧
        ∃ x ∈ A \ U, ∃ y ∈ Aᶜ \ U, ¬G.Adj x y) ∧
      ∃ F ⊆ J.edgeFinset, (∀ u ∈ C, (J.incidenceFinset u ∩ F).card=j) ∧
        (∑ e ∈ F, signedEdge (sign G A U D) e)=((Aᶜ \ U).card:ℤ)-p+j*d := by
  intro J C d
  let sg := sign G A U D
  let w := signedEdge sg
  let b : ℤ := (Aᶜ \ U).card
  let a : ℤ := (A \ U).card
  have room_at {s : ℕ} (hs : l ≤ s) : (D+1)*U.card ≤ s*(t+1) :=
    room.trans (Nat.mul_le_mul_right _ hs)
  by_cases flex : (∃ x ∈ U, ∃ y ∉ U, G.Adj x y) ∨ ∃ y ∉ U, G.degree y < D
  · obtain ⟨F,sub,deg,sum⟩ := flexible_cut_allocation G A U D k c m t cap best pos part₁ part₂ missing
      half (by omega) (by omega) margin enough inside ht high (room_at (by omega)) (room_at (by omega))
      largeA largeB flex
    exact ⟨k,0,initial.le,upper.le,by decide,by omega,F,sub,deg,by simpa [d] using sum⟩
  have isolated (x) (hx : x ∈ U) (y) (hy : y ∉ U) : ¬G.Adj x y :=
    fun adj => flex (Or.inl ⟨x,hx,y,hy,adj⟩)
  have full (x) (out : x ∉ U) : G.degree x=D :=
    Nat.le_antisymm (cap x) (Nat.le_of_not_gt (fun h => flex (Or.inr ⟨x,out,h⟩)))
  have even := rigid_edge_even G A U D isolated full
  obtain ⟨j,p,lj,ju,pone,same,below,res⟩ :=
    SignedAllocation.rigid_quota_choice a b l k (D+1-l) initial upper
  obtain ⟨z,H,subH,fixedH,degH,highH⟩ := exists_upper_cut_allocation G A U D k c m cap
    pos part₁ part₂ missing half (by omega) (by omega) margin enough inside
  let S := fixedFirst G A U D z
  have chosen : S ⊆ inner J C := filter_subset _ _
  obtain ⟨L,subL,fixedL,degL,lowL⟩ := exists_lower_cut_allocation G A U D t j cap best ht high (by omega)
    (by omega) (room_at lj) (room_at (by omega)) largeA largeB S chosen
  have qc : C.card=U.card := card_map _
  have spectrum (s : ℕ) (first : C.card ≤ s) (second : s+C.card ≤ D+1) (target : ℤ) :=
    even_edge_spectrum J C S chosen sg (sign_bounds G A U D) (exceptional_sign G A U D)
      (D+1) s (exceptional_degree G A U D cap) first second (neutral_edges G A U D) even target
  have hi := ((spectrum k (by omega) (by omega) _).mp ⟨H,subH,fixedH,degH,rfl⟩).2.1
  have lo := ((spectrum j (by omega) (by omega) _).mp ⟨L,subL,fixedL,degL,rfl⟩).1
  change b+k*d ≤ ∑ e ∈ H,w e at highH
  change (∑ e ∈ L,w e) < b-1+j*d at lowL
  change b-p+j*d ≤ b+k*d at below
  change -2*((bucket J C sg (-2)).card:ℤ) ≤ ∑ e ∈ L,w e at lo
  change (∑ e ∈ H,w e) ≤ 2*((bucket J C sg 2).card:ℤ) at hi
  obtain ⟨F,sub,_,deg,sum⟩ := (spectrum j (by omega) (by omega) (b-p+j*d)).mpr
    ⟨by omega,below.trans (highH.trans hi),same⟩
  refine ⟨j,p,lj,ju,pone,?_,F,sub,deg,sum⟩
  intro hp
  obtain ⟨oa,ob,dir⟩ := res hp
  have natOdd {n : ℕ} (h : Odd (n:ℤ)) : Odd n := by
    obtain ⟨v,hv⟩ := h
    exact ⟨n/2,by omega⟩
  have size : A.card+Aᶜ.card=Fintype.card V := by simp
  have ed : Even d := by
    change Even (a-b)
    obtain ⟨x,hx⟩ := oa
    obtain ⟨y,hy⟩ := ob
    exact ⟨x-y,by omega⟩
  exact ⟨dir,ed,isolated,full,rigid_reserved_pair G A U D (by omega) (natOdd oa) (natOdd ob)
    isolated full conform⟩

end Conformability.BipartiteAuxiliary
