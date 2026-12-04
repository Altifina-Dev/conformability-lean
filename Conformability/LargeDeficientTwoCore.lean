import Conformability.FinishTwoCorePrivate
import Conformability.TwoCoreSurvivingShores
import Conformability.PrescribeTwoCoreParities
import Conformability.SmallInnerBoundaryAlternative

/-! The large-deficiency-on-one-core assertion of §4.3. -/

namespace Conformability

open SimpleGraph Finset
open scoped Classical
open private filter_size from Conformability.PhysicalBoundaryLists
open private remainder_size from Conformability.SplitMarkedCore

set_option maxHeartbeats 2300000 in
/-- In a two-core host a linearly supported deficiency of at least Δ+1
on one of the dense shores suffices for a total (Δ+1)-coloring. -/
theorem large_deficient_two_core (τ : ℝ) (positive : 0<τ) :
    ∃ η : ℝ, 0<η ∧ ∃ N : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (D a : ℕ), N≤D → (a+1:ℝ)≤η*D → Admissible G D → (∀ v, G.degree v≤D) → Fintype.card V+1=2*D →
      (∀ v w, v≠w → G.degree v<D → G.degree w<D → G.Adj v w) → ∀ A B : Finset V,
      Disjoint A B → D≤A.card+a → D≤B.card+a → (∀ v∈A, D≤degreeInto G A v+a) →
      (∀ v∈B, D≤degreeInto G B v+a) → τ*D≤((A.filter (fun v => G.degree v<D)).card:ℝ) →
      D+1≤∑ v∈A,(D-G.degree v) → Nonempty (TotalColoring G (D+1)) := by
  obtain ⟨ε,ep,N₁,smallCase⟩ := small_inner_boundary_alternative τ positive
  obtain ⟨δ,dp,N₂,finish⟩ := finish_two_core_private τ positive
  let η := min (1/10000) (min (ε/10) (δ/100))
  refine ⟨η,lt_min (by norm_num) (lt_min (by positivity) (by positivity)),max N₁ N₂,?_⟩
  intro V _ dv G dg D a big tol admissible cap order _ A B dis la lb denseA denseB many surplus
  classical
  have ide : dv=Classical.decEq V := Subsingleton.elim _ _
  have idg : dg=Classical.decRel G.Adj := Subsingleton.elim _ _
  subst dv;subst dg
  have dreal : 0≤(D:ℝ) := Nat.cast_nonneg _
  have s := tol.trans (mul_le_mul_of_nonneg_right (min_le_left (1/10000) _) dreal)
  have e := tol.trans (mul_le_mul_of_nonneg_right ((min_le_right (1/10000) _).trans (min_le_left (ε/10) _)) dreal)
  have d := tol.trans (mul_le_mul_of_nonneg_right ((min_le_right (1/10000) _).trans (min_le_right (ε/10) _)) dreal)
  have tiny : 10000*(a+1)≤D := by exact_mod_cast (show 10000*((a:ℝ)+1)≤D by linarith)
  let t := 2*a+2
  let u := 50*(a+1)
  have ts : (t+1:ℝ)≤ε*D := by dsimp [t];push_cast;linarith
  have us : ((u+1:ℕ):ℝ)≤δ*D := by dsimp [u];push_cast;linarith
  obtain ⟨S,bs,as',cost,fixed,half,ends⟩ := minimize_between_cores G D a cap A B dis denseA denseB (by omega)
  let K := coreSplitGraph G S
  let J := shoreGraph K
  let U := exceptionalInner S B
  let W := exceptionalOuter S A
  let n := Fintype.card ↥(S : Set V)
  let eQ := deficiency J D
  let k := 4+4*eQ/D
  have sc : n=S.card := Fintype.card_coe S
  have bSub := card_le_card bs
  have ab := (card_union_of_disjoint dis).symm.trans_le (A ∪ B).card_le_univ
  have aS := (card_union_of_disjoint as').symm.trans_le (A ∪ S).card_le_univ
  have sbA := card_compl (S∪A)
  rw [card_union_of_disjoint as'.symm] at sbA
  have eQeq : eQ=deficiency (G.induce (S : Set V)) D := core_deficiency_instance_eq _ _
  have capK := split_core_cap G S D cap
  have loads := split_core_burdens G S D
  have inner (v) : 2*(D-J.degree v)≤D := by rw [show D-J.degree v=boundaryLoad G D S v.val from loads.1 v];exact half _
  have outer (x) : 2*(crossingAtOuter K x).card≤D := by rw [loads.2];exact half _
  obtain ⟨ordS,ordX,countU,countW⟩ := two_core_split_cardinals S A B bs as'
  have split := split_core_order S
  have sizeRest : Fintype.card (StarRemainder U)+U.card=n := remainder_size U
  have few : U.card+W.card≤t := by dsimp [U,W,t];omega
  have lowU (v) (free : v ∉ U) : D-J.degree v≤t := by
    have inB : v.val ∈ B := by simpa [U,exceptionalInner] using free
    exact (loads.1 v).le.trans ((fixed _ (mem_union_right _ inB)).trans (by dsimp [t];omega))
  have lowW (x) (free : x ∉ W) : (crossingAtOuter K x).card≤t := by
    have inA : x.val ∈ A := by simpa [W,exceptionalOuter] using free
    exact (loads.2 x).le.trans ((fixed _ (mem_union_left _ inA)).trans (by dsimp [t];omega))
  have twoEnd (v) (hv : v∈U) (w) (hw : w∈U) (vw : J.Adj v w) :
      (D-J.degree v)+(D-J.degree w)<D := by
    have unmarked (s) (hs : s∈U) : s.val ∉ A∪B := by
      have off : s.val ∉ B := (mem_filter.mp hs).2
      exact fun yes => (mem_union.mp yes).elim (fun ha => disjoint_left.mp as' ha s.property) off
    have h := ends v.val w.val (unmarked v hv) (unmarked w hw) vw (iff_of_true v.property w.property)
    rw [←loads.1 v,←loads.1 w] at h
    exact Nat.lt_of_succ_le h
  obtain total|⟨oddCase,evenCase⟩ := smallCase G S A D t (by omega) ts cap admissible order.le as'.symm
    (by dsimp [t];omega) (by dsimp [t];omega) (by dsimp [t];omega) (by dsimp [t];omega) (by dsimp [t];omega)
    (fun v hv => (denseA v hv).trans (Nat.add_le_add_left (by dsimp [t];omega) _)) surplus many half
  · exact total
  let Z := univ.filter (fun v => t<D-J.degree v)
  let Y := univ.filter (fun x => t<(crossingAtOuter K x).card)
  have zU : Z ⊆ U := fun v hv => by by_contra off;exact (Nat.not_lt_of_ge (lowU v off)) (mem_filter.mp hv).2
  have yW : Y ⊆ W := fun x hx => by by_contra off;exact (Nat.not_lt_of_ge (lowW x off)) (mem_filter.mp hx).2
  have zm := card_le_card zU
  have ym := card_le_card yW
  have imb : shoreImbalance D n≤t := by dsimp [shoreImbalance,t];omega
  have Kbudget : 100*eQ≤(D/2)*D := by
    have lim : eQ≤B.card*a := eQeq.le.trans cost
    have bbound : B.card≤2*D := by omega
    have tol' : 200*a≤D/2 := by omega
    nlinarith only [Nat.mul_le_mul_right a bbound,Nat.mul_le_mul_right D tol',lim]
  have kbd : k≤4+8*a := by
    have dp' : 0<D := by omega
    have m : 4*eQ≤(8*a)*D := by
      have lim := eQeq.le.trans cost
      have bl : B.card≤2*D := by omega
      nlinarith only [Nat.mul_le_mul_right a bl,lim]
    dsimp [k]
    exact Nat.add_le_add_left (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul dp').mpr (by nlinarith))) _
  have bigEnough : 100*(shoreImbalance D n+U.card+W.card+3)≤D := by dsimp [t] at *;omega
  obtain ⟨O,P,E,p,rare,⟨groups⟩,align⟩ := prescribe_two_core_parities K D U W Z capK bigEnough Kbudget inner outer
    (fun v hv => by
      have h := (mem_filter.mp hv).2
      change t<D-J.degree v at h
      change J.degree v+Z.card≤D
      omega) twoEnd (by
      intro mod
      obtain ⟨lt,bnd⟩ := oddCase (Nat.odd_iff.mpr (by rwa [←sc]))
      refine ⟨?_,fun v => ?_,fun x => ?_⟩
      · change shoreParityCount D n<eQ
        simpa only [sc,eQeq,shoreParityCount] using lt
      · rw [loads.1,show deficiency (shoreGraph K) D=deficiency (G.induce (S : Set V)) D from eQeq,show Fintype.card ↥(S : Set V)=S.card from sc]
        exact bnd _
      · rw [loads.2,show deficiency (shoreGraph K) D=deficiency (G.induce (S : Set V)) D from eQeq,show Fintype.card ↥(S : Set V)=S.card from sc]
        exact bnd _) (by
      intro mod
      have lt := evenCase (Nat.even_iff.mpr (by rwa [←sc]))
      change min (shoreParityCount D n) (D-2)<eQ
      simpa only [sc,eQeq,shoreParityCount] using lt)
  have survive := two_core_surviving_degrees G S A B bs as' D a denseA denseB
  have priv := outer_private_preserved G S A as' D
  let : Nonempty (CoreOutside S) := Fintype.card_pos_iff.mp (by omega)
  have nameRoom : 4*(t+t)+(2*k+t)+(D/2+t+(t+t))+P.card+E.card+t<D+1 := by
    change P.card+E.card≤shoreImbalance D n+2 at rare
    dsimp [t] at *;omega
  obtain ⟨colored⟩ := finish K D k t t u U W O P E p Z Y groups (by omega) us capK
    (by omega) few (by omega) (by dsimp [t];omega) inner outer
    (fun v hv => Nat.le_of_not_gt (fun heavy => hv (mem_filter.mpr ⟨mem_univ _,heavy⟩)))
    (fun x hx => Nat.le_of_not_gt (fun heavy => hx (mem_filter.mpr ⟨mem_univ _,heavy⟩))) lowU lowW
    (fun x hx => by have hh := (mem_filter.mp hx).2;change t<(crossingAtOuter K x).card at hh;omega) nameRoom
    (by dsimp [t];omega) (by dsimp [t,u];omega) (by dsimp [t,u];omega)
    (by change D≤Fintype.card (StarRemainder U)+u;dsimp only [u];omega)
    (by change Fintype.card (StarRemainder U)≤D+u;dsimp only [u];omega)
    (by dsimp [W];rw [ordX];dsimp [u];omega) (by dsimp [W];rw [ordX];dsimp [u];omega)
    (fun x => by
      have hh := survive.2 x
      change D≤(afterStars (exteriorGraph K) W).degree x+a at hh
      change D+1-(afterStars (exteriorGraph K) W).degree x≤u
      dsimp only [u];omega)
    (by rw [priv.1];exact surplus) (by rw [priv.2];exact many) align
  let iso := coreSplitEquiv S
  exact colored.of_occurs ⟨iso.symm.toEmbedding,fun {x y} h => by change G.Adj (iso (iso.symm x)) (iso (iso.symm y));simpa using h⟩

end Conformability
