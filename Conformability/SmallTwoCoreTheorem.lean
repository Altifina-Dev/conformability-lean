import Conformability.OddSmallTwoCoreCompletion
import Conformability.EvenSmallTwoCoreCompletion
import Conformability.SparseSmallTwoCoreCompletion
import Conformability.SplitTwoCoreGeometry

namespace Conformability.CrossingSelection
open SimpleGraph Finset
open scoped Classical

private theorem core_neighbors_instance_eq {V : Type*} (G : SimpleGraph V) (v : V) (W : Finset V)
    {a b : DecidableEq V} {f g : Fintype (G.neighborSet v)} :
    (letI := a; letI := f; (G.neighborFinset v∩W).card) =
      (letI := b; letI := g; (G.neighborFinset v∩W).card) := by
  cases Subsingleton.elim a b
  cases Subsingleton.elim f g
  rfl

set_option maxHeartbeats 1300000 in
/-- The full small-deficiency part of the two-core theorem, with a common
threshold chosen before the original graph and no supplied boundary data. -/
theorem small_two_core_theorem :
    ∃ η : ℝ, 0<η ∧ ∃ N : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (D a : ℕ), N≤D → (a+1:ℝ)≤η*D → Admissible G D → (∀ v, G.degree v≤D) →
      Fintype.card V+1≤2*D → ∀ (A B W : Finset V), Disjoint A B → A∪B⊆W → deficiency (G.induce (W : Set V)) D<D →
      D≤A.card+a → D≤B.card+a → (∀ v∈A, D≤degreeInto G A v+a) → (∀ v∈B, D≤degreeInto G B v+a) →
      Nonempty (TotalColoring G (D+1)) := by
  obtain ⟨β,pos,N₁,oddCase⟩ := odd_small_two_core_completion
  obtain ⟨ke,keBig,N₂,evenCase⟩ := even_small_two_core_completion
  obtain ⟨ks,ksBig,N₃,sparseCase⟩ := sparse_small_two_core_completion
  let k := max ke ks
  have kp : 0<k := by have := le_max_left ke ks;dsimp [k];omega
  have kr : (0:ℝ)<k := by exact_mod_cast kp
  have dm : (0:ℝ)<200*k*k := by positivity
  let η : ℝ := min (β/2) (1/(200*k*k))
  refine ⟨η,lt_min (by positivity) (one_div_pos.mpr dm),max (max N₁ N₂) N₃,?_⟩
  intro V _ dv G dr D a big loss admissible cap order A B W dis incl budget la lb left right
  classical
  have vd : dv=Classical.decEq V := Subsingleton.elim _ _
  have gd : dr=Classical.decRel G.Adj := Subsingleton.elim _ _
  subst dv;subst dr
  let t := 2*a+2
  have s := loss.trans (mul_le_mul_of_nonneg_right (min_le_right (β/2) _) (Nat.cast_nonneg D))
  have o := loss.trans (mul_le_mul_of_nonneg_right (min_le_left (β/2) _) (Nat.cast_nonneg D))
  have beta : (t:ℝ)≤β*D := by dsimp [t];push_cast;linarith
  have cut : 100*t≤D/(k*k) := by
    apply (Nat.le_div_iff_mul_le (Nat.mul_pos kp kp)).mpr
    have q : (a:ℝ)+1≤(D:ℝ)/(200*k*k) := by simpa [div_eq_mul_inv,mul_comm] using s
    have high := (le_div_iff₀ dm).mp q
    dsimp [t];exact_mod_cast (show 100*(2*(a:ℝ)+2)*((k:ℝ)*k)≤D by nlinarith only [high])
  have smaller (j : ℕ) (jp : 0<j) (jk : j≤k) : 100*t≤D/(j*j) :=
    cut.trans (Nat.div_le_div_left (Nat.mul_le_mul jk jk) (Nat.mul_pos jp jp))
  have fit : 100*t≤D := cut.trans (Nat.div_le_self ..)
  obtain ⟨S,A₀,B₀,aA,bB,ins,ab,szA,szB,_,ex,denA,denB,bd,branch⟩ :=
    prepare_two_core_boundary G D a cap order A B W dis incl budget left right la lb (by dsimp [t] at fit;omega)
  obtain ⟨L,R,U,cl,cr,cu,lr,lu,ru,cover,dl,dr⟩ := split_two_core_geometry G S A₀ B₀ ab ins
  let K := coreSplitGraph G S
  let H := G.induce (S : Set V)
  let e := coreSplitEquiv S
  have back : Occurs G K := ⟨e.symm.toEmbedding,fun {x y} h => by simpa [e,K,coreSplitGraph] using h⟩
  have ak : Admissible K D := by
    rcases admissible with ⟨conf,exclude⟩
    constructor
    · intro m J _ h d
      obtain ⟨i,hi⟩ := h
      exact conf _ _ ⟨i.trans e.toEmbedding,fun {_ _} hx => hi hx⟩ d
    · intro even a z az h
      obtain ⟨i,hi⟩ := h
      exact exclude even a z az ⟨i.trans e.toEmbedding,fun {_ _} hx => hi hx⟩
  have size := split_core_order S
  have sc : Fintype.card ↥(S : Set V)=S.card := Fintype.card_coe S
  have capK := split_core_cap G S D cap
  have orderK : Fintype.card ↥(S : Set V)+Fintype.card (CoreOutside S)+1≤2*D := by omega
  have eqd : deficiency (shoreGraph K) D=deficiency H D := core_deficiency_instance_eq H D
  have delta : deficiency (shoreGraph K) D<D := eqd.trans_lt bd
  have extL (v) (hv : v∈L) : D≤((shoreGraph K).neighborFinset v∩L).card+t := by
    rw [(dl _ hv).2];have := denA _ (dl _ hv).1;dsimp [t];omega
  have extR (v) (hv : v∈R) : D≤((shoreGraph K).neighborFinset v∩R).card+t := by
    rw [(dr _ hv).2];have := denB _ (dr _ hv).1;dsimp [t];omega
  have minL : D≤L.card+t := by dsimp [t];omega
  have minR : D≤R.card+t := by dsimp [t];omega
  have smallU : U.card≤t := by dsimp [t];omega
  have sizes := card_le_univ (L∪R)
  rw [card_union_of_disjoint lr] at sizes
  have doneK : Nonempty (TotalColoring K (D+1)) := by
    rcases branch with small|⟨more,light,margin⟩
    · by_cases odd : Odd S.card
      · have tar : boundaryParityTarget D S.card=S.card-(D+1) := by simp [boundaryParityTarget,Nat.odd_iff.mp odd]
        rw [tar] at small
        change deficiency H D≤_ at small
        apply oddCase K ((le_max_left ..).trans ((le_max_left ..).trans big)) ak capK orderK (sc ▸ odd)
          (by rw [sc,eqd];dsimp [t] at fit minL minR;change L.card+R.card≤Fintype.card ↥(S : Set V) at sizes;omega) L R U t lr lu ru (by ext v;simpa only [mem_union,mem_univ] using (Finset.ext_iff.mp cover v)) beta smallU minL (by omega) minR (by omega) (fun v hv => (extL v hv).trans_eq (congrArg (·+t) (core_neighbors_instance_eq _ _ _)))
          (fun v hv => (extR v hv).trans_eq (congrArg (·+t) (core_neighbors_instance_eq _ _ _)))
      · have even := Nat.not_odd_iff_even.mp odd
        have tar : boundaryParityTarget D S.card=2*(D+1)-S.card := by simp [boundaryParityTarget,Nat.even_iff.mp even]
        rw [tar] at small
        change deficiency H D≤_ at small
        apply evenCase K ((le_max_right ..).trans ((le_max_left ..).trans big)) capK ak orderK (sc ▸ even)
          (by rw [sc,eqd];omega) L R U t lr lu ru (by ext v;simpa only [mem_union,mem_univ] using (Finset.ext_iff.mp cover v)) smallU (smaller ke (by omega) (le_max_left ..)) minL minR (fun v hv => (extL v hv).trans_eq (congrArg (·+t) (core_neighbors_instance_eq _ _ _)))
          (fun v hv => (extR v hv).trans_eq (congrArg (·+t) (core_neighbors_instance_eq _ _ _)))
    · obtain ⟨il,ol⟩ := split_core_burdens G S D
      have limited (v : V) : 2*boundaryLoad G D S v≤min D (deficiency H D+boundaryParityTarget D S.card) :=
        le_min (light v) (margin v)
      apply sparseCase K ((le_max_right ..).trans big) capK orderK delta (by rw [sc,eqd];exact more.le)
        (fun v => by rw [il,eqd,sc];exact limited _) (fun x => by rw [ol,eqd,sc];exact limited _)
        L R U t lr lu ru (by ext v;simpa only [mem_union,mem_univ] using (Finset.ext_iff.mp cover v)) (smaller ks (by omega) (le_max_right ..)) smallU minL minR (fun v hv => (extL v hv).trans_eq (congrArg (·+t) (core_neighbors_instance_eq _ _ _)))
          (fun v hv => (extR v hv).trans_eq (congrArg (·+t) (core_neighbors_instance_eq _ _ _)))
  obtain ⟨col⟩ := doneK
  exact col.of_occurs back
end Conformability.CrossingSelection
