import Conformability.CommonTwoCoreCompletion
import Conformability.SurvivingShoreGeometry
import Conformability.TwoCoreFinishScale

namespace Conformability.CrossingSelection
open SimpleGraph Finset
open scoped Classical

/-- Finish the surviving graph in all three small-deficiency preparations.
The crossing tree is the physical one in the original inner graph before
its high stars were removed. The final coloring realizes those same lists. -/
theorem small_residual_core_completion :
    ∃ k : ℕ, 10000≤k ∧ ∃ N : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      {D : ℕ}, N≤D → ∀ (A B Z Y : Finset V) (a : ℕ), 100*a≤D/(k*k) →
      Disjoint A B → Disjoint A (Z∪Y) → Disjoint B (Z∪Y) → Disjoint Z Y → A∪B∪(Z∪Y)=univ →
      Y.card≤a → D≤A.card+a → A.card≤D+a → D≤B.card+a → B.card≤D+a →
      (∀ v∉Z, D≤G.degree v+D/k) →
      (∀ v∈A, (G.neighborFinset v\A).card≤a+D/(k*k)) →
      (∀ v∈B, (G.neighborFinset v\B).card≤a+D/(k*k)) →
      ∀ (P : V → Finset (Fin (D+1))) (c : (afterStars G Z).Coloring (Fin (D+1))),
      (∀ v : ↥Zᶜ, ∀ i∈P v.val, c v≠i) →
      (∀ v : ↥Zᶜ, (P v.val).card=(afterStars G Z).degree v) →
      (∀ i, Even ((univ.filter (fun v : ↥Zᶜ => i∈P v.val)).card)) →
      (∀ v∉Z, (P v)ᶜ.card≤1+D/k+k) →
      (∀ i, (univ.filter (fun v : ↥Zᶜ => i∉P v.val)).card≤5*a+10+k) →
      ∀ R : PhysicalCrossingTree G A B Z D P, R.LoadAtMost (a+D/(k*k)+1) →
      Nonempty (ListEdgeColoring (afterStars G Z) (fun v => P v.val)) := by
  obtain ⟨ε,pos,N₀,complete⟩ := common_two_core_completion
  obtain ⟨k,large,N,scales⟩ := two_core_finish_scale ε pos (max N₀ 1)
  refine ⟨k,large,N,?_⟩
  intro V _ G _ D big A B Z Y a small ab az bz zy part ys la ua lb ub low left right P c avoid rows even oc ol R load
  classical
  let W := ↥Zᶜ
  let H := afterStars G Z
  let A' := survivingShore Z A
  let B' := survivingShore Z B
  let Y' := survivingShore Z Y
  let r := a+D/(k*k)+1
  let b := 2*(D/k)+10
  have scale := scales D big a small
  change 0<b ∧ 100*b≤D+1 ∧ a≤b ∧ r≤b ∧ 1+D/k+k≤b ∧ 5*a+10+k≤b ∧ _ at scale
  obtain ⟨bp,bs,abound,rb,rowBound,colBound,mass⟩ := scale
  obtain ⟨ca,cb,cy,dis,dY,cover,capA,capB,degA,degB⟩ := surviving_geometry A B Z Y ab az bz zy part D (D/k) (a+D/(k*k)) low left right
  have eqA : A'.card=A.card := ca
  have eqB : B'.card=B.card := cb
  have mA := mass A.card la ua
  have mB := mass B.card lb ub
  have sizeA : N₀≤A'.card := eqA ▸ ((le_max_left ..).trans mA.1)
  have sizeB : N₀≤B'.card := eqB ▸ ((le_max_left ..).trans mB.1)
  have min (W : Finset ↥Zᶜ) (m : ℕ) (eq : W.card=m) (nz : 1≤m)
      (rate : ∀ d, D≤d+D/k+r → 3*m≤4*d)
      (bound : ∀ v : W, D≤(H.induce (W : Set ↥Zᶜ)).degree v+D/k+(a+D/(k*k))) :
      3*W.card≤4*(H.induce (W : Set ↥Zᶜ)).minDegree := by
    let inst : Nonempty (W : Set ↥Zᶜ) := by
      obtain ⟨w,hw⟩ := card_pos.mp (show 0<W.card by omega)
      exact ⟨⟨w,hw⟩⟩
    obtain ⟨v,hv⟩ := (H.induce (W : Set ↥Zᶜ)).exists_minimal_degree_vertex
    rw [eq,hv]
    exact rate _ (by have := bound v;dsimp [r];omega)
  have dx := min A' A.card eqA ((le_max_right ..).trans mA.1) mA.2.2 degA
  have dy := min B' B.card eqB ((le_max_right ..).trans mB.1) mB.2.2 degB
  have lowRow (v : ↥Zᶜ) := (oc v.val (mem_compl.mp v.property)).trans rowBound
  have smallA : a≤D := (show a≤100*a by omega).trans (small.trans (Nat.div_le_self ..))
  have small2 : 2*a≤D := (show 2*a≤100*a by omega).trans (small.trans (Nat.div_le_self ..))
  obtain ⟨T,dec,L,cross,conn,degree,loads,allowed,uses,separate⟩ := residual_physical_crossings R r load
  apply complete H c (fun v => P v.val) A' B' Y' ∅ dis dY cover T L conn cross b bp bs
    (cy ▸ ys.trans abound) (by rw [eqA,eqB];omega) (fun v hv => (capA v hv).trans (by dsimp [r] at rb;omega))
    (fun v hv => (capB v hv).trans (by dsimp [r] at rb;omega)) (fun v => (loads v).trans rb) degree allowed avoid uses separate
    (by simp) (fun v _ => lowRow v) (fun v _ _ => lowRow v) (fun v _ => (lowRow v).trans (by omega))
  · intro i
    apply (card_le_card (filter_subset_filter _ (subset_univ (A'∪B')))).trans
    exact (ol i).trans colBound
  · exact rows
  · exact even
  · rw [eqA];exact mA.2.1
  · rw [eqB];exact mB.2.1
  · exact sizeA
  · exact sizeB
  · exact dx
  · exact dy
end Conformability.CrossingSelection
