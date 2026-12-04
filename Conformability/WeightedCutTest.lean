import Conformability.WeightedCutCompletion
import Conformability.WeightedTwoCorePreparation
import Conformability.CutResidualGeometry
import Conformability.SmallTwoCoreTheorem

namespace Conformability.CrossingSelection
open SimpleGraph Finset
open scoped Classical
open private filter_card_eq from Conformability.GeometricPathLabels

set_option maxHeartbeats 1700000 in
/-- The cut test of Section 4.2 on the original admissible graph. The
paths through a chosen eligible exceptional vertex have individual cap D/k. -/
theorem weighted_cut_test :
    ∃ k : ℕ, 10000≤k ∧ ∃ η : ℝ, 0<η ∧ ∃ N : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (D a : ℕ), N≤D → (a+1:ℝ)≤η*D →
      Admissible G D → (∀ v, G.degree v≤D) → Fintype.card V+1≤2*D →
      ∀ A B Y T : Finset V, Disjoint A B → Disjoint (A∪B) Y → A∪B∪Y=univ → T⊆Y → Y.card≤a →
      D≤A.card+a → D≤B.card+a → (∀ v∈A, D≤degreeInto G A v+a) → (∀ v∈B, D≤degreeInto G B v+a) →
      (∀ v∈T, D≤G.degree v+a) →
      D≤(∑ v∈A, (G.neighborFinset v∩B).card)+
        ∑ v∈T, min (min (G.neighborFinset v∩A).card (G.neighborFinset v∩B).card) (D/k) →
      Nonempty (TotalColoring G (D+1)) := by
  obtain ⟨k,large,N₁,finish⟩ := weighted_cut_completion
  obtain ⟨β,pos,N₂,small⟩ := small_two_core_theorem
  have kp : 0<k := by omega
  have rp : (0:ℝ)<k := by exact_mod_cast kp
  have denom : (0:ℝ)<100*k*k := by positivity
  let η : ℝ := min β (1/(100*k*k))
  refine ⟨k,large,η,lt_min pos (one_div_pos.mpr denom),max (max N₁ N₂) (100*k*k),?_⟩
  intro V _ dv G dg D a big loss ad cap order A B Y T ab away cover ty ys la lb left right eligible count
  classical
  have vd : dv=Classical.decEq V := Subsingleton.elim _ _
  have gd : dg=Classical.decRel G.Adj := Subsingleton.elim _ _
  subst dv;subst dg
  have oa := loss.trans (mul_le_mul_of_nonneg_right (min_le_left β _) (Nat.cast_nonneg D))
  have ka := loss.trans (mul_le_mul_of_nonneg_right (min_le_right β _) (Nat.cast_nonneg D))
  have tick : 100*a≤D/(k*k) := by
    apply (Nat.le_div_iff_mul_le (Nat.mul_pos kp kp)).mpr
    have q : (a:ℝ)+1≤(D:ℝ)/(100*k*k) := by simpa [div_eq_mul_inv,mul_comm] using ka
    have m := (le_div_iff₀ denom).mp q
    exact_mod_cast (show 100*(a:ℝ)*(k*k)≤D by nlinarith only [m,denom])
  have base : 100*k*k≤D := (le_max_right ..).trans big
  let h := D/k
  have hk : 100*k≤h := (Nat.le_div_iff_mul_le kp).mpr base
  have ah : 100*a≤h := tick.trans (Nat.div_le_div_left (Nat.le_mul_of_pos_right k kp) kp)
  have cut : 100*a≤D := tick.trans (Nat.div_le_self ..)
  have posD : 0<D := by have := Nat.div_le_self D k;dsimp [h] at hk;omega
  have side (W : Finset V) (den : ∀ v∈W, D≤degreeInto G W v+a) (v) (vw : v∈W) :
      (G.neighborFinset v\W).card≤h := by
    have inside : (G.neighborFinset v∩W).card=degreeInto G W v := by
      unfold degreeInto;congr 1;ext u;simp [and_comm]
    have n := card_sdiff_add_card_inter (G.neighborFinset v) W
    rw [inside,G.card_neighborFinset_eq_degree] at n
    have := cap v;have := den _ vw;omega
  obtain ⟨F,L,R,_,support,loaded⟩ := eligible_cut_crossings A B Y T ab (away.mono_left subset_union_left)
    (away.mono_left subset_union_right) ty count (side A left) (side B right) le_rfl
  let p (j : Fin D) : MarkedCrossing G A B := ⟨F.path j,F.start j,F.finish j,L j,R j⟩
  obtain ⟨S,inc,edgeCap,safe,live,total⟩ := minimize_with_cut_paths cap (by omega) (by omega : 4*a<D)
    A B Y T cover ys left right eligible F.path support
  by_cases scarce : deficiency (G.induce (S : Set V)) D<D
  · exact small G D a ((le_max_right ..).trans ((le_max_left ..).trans big)) oa ad cap order A B S ab inc scarce la lb left right
  let K := coreSplitGraph G S
  let J := shoreGraph K
  let e := deficiency J D
  let Z := univ.filter (fun v : ↥(S : Set V) => h<D-J.degree v)
  let H := J.deleteEdges (insideCenters J Z).edgeSet
  let Ls := insideShore S A
  let Rs := insideShore S B
  let Es := insideShore S Y
  let w (v : ↥(S : Set V)) : ℝ := cutPathLoad F.path v.val
  have ec : e=deficiency (G.induce (S : Set V)) D := core_deficiency_instance_eq _ D
  have enough : D≤e := by rw [ec];omega
  have en : e≤2*a*D := ec.trans_le edgeCap
  obtain ⟨burden,outerBurden⟩ := split_core_burdens G S D
  have core (v : ↥(S : Set V)) (vx : v.val∈A∪B) : D-J.degree v≤a := by
    change D-(shoreGraph (coreSplitGraph G S)).degree v≤a
    rw [burden,boundaryLoad,ite_eq_left (show v.val∈S from v.property)]
    have upwards (W : Finset V) (sub : W⊆A∪B) : degreeInto G W v.val≤degreeInto G S v.val :=
      card_le_card (filter_subset_filter _ (sub.trans inc))
    rcases mem_union.mp vx with va|vb
    · have := left _ va;have := upwards A subset_union_left;omega
    · have := right _ vb;have := upwards B subset_union_right;omega
  have clean (v : ↥(S : Set V)) (vx : v.val∈A∪B) : v∉Z := fun vz => by
    have := (mem_filter.mp vz).2;have := core v vx;omega
  have outside : Z⊆Es := by
    intro v vz
    exact (mem_insideShore _).mpr ((mem_union.mp (cover ▸ mem_univ v.val : v.val∈A∪B∪Y)).resolve_left (fun x => clean v x vz))
  obtain ⟨cl,cr,cy,lr,ly,part,boundL,boundR,denL,denR,ordinary,ind⟩ :=
    cut_residual_geometry G S A B Y Z D a cap ab away cover inc clean left right
  have cZ := (card_le_card outside).trans (cy.trans ys)
  have chars := split_core_order S
  have ss : Fintype.card ↥(S : Set V)=S.card := Fintype.card_coe S
  have sumSize := card_le_card inc
  rw [card_union_of_disjoint ab] at sumSize
  have all := congrArg Finset.card cover
  rw [card_union_of_disjoint away,card_union_of_disjoint ab,card_univ] at all
  have num := weighted_cut_scale large base tick en (by omega : 2*D≤Fintype.card ↥(S : Set V)+2*a)
    (by omega : Fintype.card (CoreOutside S)≤a) cZ
  obtain ⟨_,_,_,_,_,budget,ratio,margin,_⟩ := num
  have abundant : D+2≤Fintype.card ↥(S : Set V) := by omega
  have orderS : Fintype.card ↥(S : Set V)≤2*D := by omega
  have parity : boundaryParityTarget D (Fintype.card ↥(S : Set V))≤D := by unfold boundaryParityTarget;split <;> omega
  have plow (i : Fin D) (v : ↥(S : Set V)) (t : (p i).path.Touches v.val) : D-J.degree v≤2*a :=
    (burden v).trans_le (live i _ t).2
  have notHigh (i : Fin D) (v : ↥(S : Set V)) (t : (p i).path.Touches v.val) : v∉Z := fun vz => by
    have := (mem_filter.mp vz).2;have := plow i v t;omega
  have zero (v : ↥(S : Set V)) (vz : v∈Z) : w v=0 := by
    have eq : univ.filter (fun j => (F.path j).Touches v.val)=∅ :=
      eq_empty_iff_forall_notMem.mpr fun j hj => notHigh j v (mem_filter.mp hj).2 vz
    simp [w,cutPathLoad,eq]
  have low (v : ↥(S : Set V)) (no : v∉Z) : D-J.degree v≤h := by
    by_contra! hi;exact no (mem_filter.mpr ⟨mem_univ _,hi⟩)
  obtain ⟨P,c,avoid,rows,even,omitLow,omitHigh,omitCol,weighted,glue⟩ :=
    weighted_two_core_preparation K D k Z (by omega) (split_core_cap G S D cap) abundant orderS
      (fun v => (congrArg (2*·) (burden v)).trans_le (safe _))
      (fun x => (congrArg (2*·) (outerBurden x)).trans_le (safe _))
      (by change D≤e+_;omega) (by change D/2≤e;omega) (parity.trans enough) budget
      (fun v hv => (mem_filter.mp hv).2.le) low margin w h (Nat.cast_nonneg _) (fun _ => Nat.cast_nonneg _)
      (fun v => by change ((cutPathLoad F.path v.val:ℕ):ℝ)≤(h:ℝ);exact_mod_cast loaded v.val) zero
  obtain ⟨q,touch,dis⟩ := cut_residual_routes S A B Z p (fun j v hv => (live j v hv).1) notHigh F.edgeDisjoint
  have same (v : ↥(S : Set V)) : cutPathLoad (fun i => (q i).path) v=cutPathLoad F.path v.val :=
    congrArg Finset.card (filter_congr (fun i _ => touch i v))
  have subTotal : (∑ v : ↥(S : Set V), (D-J.degree v)*cutPathLoad F.path v.val)≤6*a*D := by
    change (∑v : ↥(S : Set V), (D-(shoreGraph (coreSplitGraph G S)).degree v)*cutPathLoad F.path v.val)≤_
    simp_rw [burden]
    have unpack : (∑v : ↥(S : Set V),boundaryLoad G D S v.val*cutPathLoad F.path v.val)=
        ∑v∈S,boundaryLoad G D S v*cutPathLoad F.path v :=
      sum_bij (fun v _ => v.val) (fun v _ => v.property) (fun _ _ _ _ eq => Subtype.ext eq)
        (fun v hv => ⟨⟨v,hv⟩,mem_univ _,rfl⟩) (fun _ _ => rfl)
    exact unpack.trans_le ((sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ => Nat.zero_le _)).trans total)
  have point (v : ↥(S : Set V)) (nv : v∉Z) : (P v)ᶜ.card≤1+(D-J.degree v) := by
    rw [card_compl,Fintype.card_fin];exact omitLow v nv
  have hw (l : Fin (D+1)) : (D/2)*(∑ v∈univ.filter (fun v => l∉P v),cutPathLoad (fun i => (q i).path) v)≤4*(D/2)*h+2*(6*a*D) := by
    simp_rw [same]
    have bnd := weighted l
    dsimp [w] at bnd
    have n : (D/2)*(∑ v∈univ.filter (fun v => l∉P v),cutPathLoad F.path v.val)≤4*(D/2)*h+
        2*(∑ v : ↥(S : Set V), (D-J.degree v)*cutPathLoad F.path v.val) := by exact_mod_cast bnd
    omega
  have result := finish H ((le_max_left ..).trans ((le_max_left ..).trans big)) tick Ls Rs Es Z lr ly part
    (cy.trans ys) cZ (by change D≤(insideShore S A).card+a;omega)
    (by change (insideShore S A).card≤D+a;omega) (by change D≤(insideShore S B).card+a;omega)
    (by change (insideShore S B).card≤D+a;omega) boundL boundR denL denR ordinary ind P c avoid (fun v => (rows v).trans (core_degree_instance_eq H v)) even
    (fun v no => (point v no).trans (Nat.add_le_add_left (low v no) _)) (fun v => by rw [card_compl,Fintype.card_fin];exact omitHigh v)
    (fun l => by
      have sub : (Ls∪Rs).filter (fun v => l∉P v)⊆univ.filter (fun v => v∉Z ∧ l∉P v) := by
        intro v hv;obtain ⟨vw,no⟩ := mem_filter.mp hv;exact mem_filter.mpr ⟨mem_univ _,ordinary v vw,no⟩
      exact (card_le_card sub).trans ((filter_card_eq _ _ _ _).trans_le ((omitCol l).trans (show 2+(4+4*e/D)≤6+8*a by omega))))
    q dis (fun v => (same v).trans_le (loaded v.val)) (fun i v hv =>
      (point v (notHigh i v ((touch i v).mp hv))).trans (Nat.add_le_add_left (plow i v ((touch i v).mp hv)) _)) hw
  obtain ⟨col⟩ := glue result.some
  let rel := coreSplitEquiv S
  exact col.of_occurs ⟨rel.symm.toEmbedding,fun {x y} h => by change G.Adj (rel (rel.symm x)) (rel (rel.symm y));simpa using h⟩

end Conformability.CrossingSelection
