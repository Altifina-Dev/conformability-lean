import Conformability.RetainedOriginalCoordinates
import Conformability.DensePrivateShore
import Conformability.EvenAdmissibleRobustCore

namespace Conformability

open SimpleGraph Finset
open scoped Classical
open private fullDegree_of_deficiency_lt from Conformability.AdmissibleOddCore
open private count_le_degree from Conformability.CoreBoundaryMove
open private filter_size from Conformability.PhysicalBoundaryLists

private theorem load_from_dense_shore {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (T A : Finset V) (x : V) :
    degreeInto G T x + degreeInto G A x ≤ G.degree x+(T∩A).card := by
  classical
  let L := T.filter (G.Adj x)
  let R := A.filter (G.Adj x)
  have both : L∩R⊆T∩A := fun w hw => mem_inter.mpr ⟨(mem_filter.mp (mem_inter.mp hw).1).1,(mem_filter.mp (mem_inter.mp hw).2).1⟩
  have all : L∪R⊆G.neighborFinset x := by
    intro w hw
    apply (G.mem_neighborFinset x w).mpr
    exact (mem_union.mp hw).elim (fun h => (mem_filter.mp h).2) (fun h => (mem_filter.mp h).2)
  have h := (card_le_card all).trans (G.card_neighborFinset_eq_degree x).le
  have h' := card_le_card both
  have eq := card_union_add_card_inter L R
  change L.card + R.card ≤ _
  omega

set_option maxHeartbeats 1300000 in
/-- Finish the even small-deficiency shore after the optional move, while
preserving the entire private surplus on the original dense shore A. -/
theorem small_inner_even_total (τ : ℝ) (hp : 0<τ) :
    ∃ η : ℝ, 0<η ∧ ∃ N : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (T A : Finset V) (D a : ℕ), N≤D → (a+1:ℝ)≤η*D → (∀ v, G.degree v≤D) → Admissible G D →
      Fintype.card V+1≤2*D → D+1≤T.card → T.card≤D+a → Even T.card →
      deficiency (G.induce (T : Set V)) D+2≤D → T.card+deficiency (G.induce (T : Set V)) D≤2*(D+1) →
      (T.card+deficiency (G.induce (T : Set V)) D<2*(D+1) ∨ ∀ v, 2*boundaryLoad G D T v≤D) →
      (T∩A).card≤1 → (T∪A)ᶜ.card≤a → D≤A.card+a → A.card≤D+a → (∀ v∈A, D≤degreeInto G A v+a) →
      D+1≤∑ v∈A,(D-G.degree v) → τ*D≤((A.filter (fun v => G.degree v<D)).card:ℝ) →
      Nonempty (TotalColoring G (D+1)) := by
  obtain ⟨ε,ep,N₁,finish⟩ := dense_private_shore τ hp
  obtain ⟨N₂,prepare⟩ := even_core_inner_of_gap (1/2) (by norm_num) (by norm_num)
  let η := min (ε/8) (1/100)
  refine ⟨η,lt_min (by positivity) (by norm_num),max N₁ N₂,?_⟩
  intro V _ _ G _ T A D a big tol cap adm order large upper ev budget room alternative moved exc la ua dense surplus many
  classical
  let K := coreSplitGraph G T
  let J := shoreGraph K
  let Z := centersOffShore T A
  have tiny : 100*(a+1)≤D := by
    have hh := tol.trans (mul_le_mul_of_nonneg_right (min_le_right (ε/8) _) (Nat.cast_nonneg D))
    exact_mod_cast (show 100*((a:ℝ)+1)≤D by linarith)
  have tol' : ((a+3+1:ℕ):ℝ)≤ε*D := by
    have hh := tol.trans (mul_le_mul_of_nonneg_right (min_le_left (ε/8) (1/100)) (Nat.cast_nonneg D))
    push_cast; linarith
  have card : Fintype.card ↥(T : Set V)=T.card := Fintype.card_coe T
  have ext := split_core_order T
  have capK := split_core_cap G T D cap
  have eqd : deficiency J D = deficiency (G.induce (T : Set V)) D := core_deficiency_instance_eq _ _
  have sub : Occurs J G := ⟨⟨Subtype.val,Subtype.val_injective⟩,fun {_ _} h => h⟩
  have jcap (x : ↥(T : Set V)) : J.degree x≤D := (core_degree_instance_eq (G.induce (T : Set V)) x).le.trans
    ((degreeInto_induce G T x).le.trans ((count_le_degree G T x.val).trans (cap _)))
  have conf := adm.conformable_of_occurs sub (fullDegree_of_deficiency_lt J jcap (by omega))
  have total : Fintype.card (CoreBoundaryEdge K D) = deficiency J D := coreBoundary_total_card K capK
  have cut : Fintype.card (CrossingAt K)≤Fintype.card (CoreBoundaryEdge K D) := Fintype.card_le_of_injective Sum.inl Sum.inl_injective
  have outer (x : CoreOutside T) : (univ.filter (fun e : CoreBoundaryEdge K D => boundaryOuter e=some x)).card =
      degreeInto G T x.val := by
    apply ((filter_size _ _ _ _).trans (coreBoundary_outer_card K D x)).trans
    unfold degreeInto
    apply card_bij (fun v _ => v.val)
    · intro v hv; exact mem_filter.mpr ⟨v.property,(mem_filter.mp hv).2⟩
    · intro _ _ _ _ eq; exact Subtype.ext eq
    · intro v hv
      let w : ↥(T : Set V) := ⟨v,(mem_filter.mp hv).1⟩
      exact ⟨w,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2⟩,rfl⟩
  obtain ⟨p,⟨inside⟩⟩ := prepare D ((le_max_right ..).trans big) K capK (by omega) (by omega) (by rwa [card])
    conf (by change _+deficiency J D≤_;omega) (by change deficiency J D+2≤_;omega) (by omega) (by
      intro equality lots x h
      change Fintype.card ↥(T : Set V)+deficiency J D=_ at equality
      change D+1≤2*deficiency J D at lots
      rcases alternative with slack|light
      · omega
      · have hh := light x.val
        rw [boundaryLoad,ite_eq_right x.property] at hh
        have same : Fintype.card (CoreBoundaryEdge K D) = degreeInto G T x.val :=
          h.symm.trans ((filter_size _ _ _ _).trans (outer x))
        omega) (fun even a b ab occurs => by
          obtain ⟨i,hi⟩ := occurs
          obtain ⟨j,hj⟩ := sub
          exact adm.2 even a b ab ⟨i.trans j,fun {_ _} h => hj (hi h)⟩) (by
            have hh : 2*Fintype.card ↥(T : Set V)≤3*D := by omega
            exact_mod_cast (show (Fintype.card ↥(T : Set V):ℝ)≤(2-1/2)*(D:ℝ) by
              have r : 2*(Fintype.card ↥(T : Set V):ℝ)≤3*(D:ℝ) := by exact_mod_cast hh
              linarith))
  obtain ⟨outerSize,_,membership⟩ := centers_geometry T A
  obtain ⟨stars⟩ := p.color_exterior_stars capK (by omega) (outerCenters Z) (by
    intro u heavy
    apply (membership u).mpr
    intro inA
    have hh := load_from_dense_shore G T A u.val
    have dd := dense _ inA
    have b := cap u.val
    have cross := (split_core_burdens G T D).2 u
    rw [boundaryLoad,ite_eq_right u.property] at cross
    change (D+1)/8 < (crossingAtOuter (coreSplitGraph G T) u).card at heavy
    omega) (by dsimp [Z];rw [outerSize];omega)
  obtain ⟨P,rows,cols,glue⟩ := retained_original_palettes G D T A cap p inside stars
  have amt : (∑ v : ↥(A : Set V), (D-G.degree v.val)) = ∑ v∈A,(D-G.degree v) := by
    exact sum_bij (fun v _ => v.val) (fun v _ => v.property) (fun _ _ _ _ h => Subtype.ext h)
      (fun v hv => ⟨⟨v,hv⟩,mem_univ _,rfl⟩) (fun _ _ => rfl)
  have support : (univ.filter (fun v : ↥(A : Set V) => 0<D-G.degree v.val)).card=(A.filter (fun v => G.degree v<D)).card := by
    apply card_bij (fun v _ => v.val)
    · intro v hv;exact mem_filter.mpr ⟨v.property,Nat.sub_pos_iff_lt.mp (mem_filter.mp hv).2⟩
    · intro _ _ _ _ h;exact Subtype.ext h
    · intro v hv; exact ⟨⟨v,(mem_filter.mp hv).1⟩,mem_filter.mpr ⟨mem_univ _,Nat.sub_pos_of_lt (mem_filter.mp hv).2⟩,rfl⟩
  obtain ⟨f⟩ := finish (G.induce (A : Set V)) D (a+3) P (fun v => D-G.degree v.val) ((le_max_left ..).trans big)
    tol' (by simp;omega) (by simp;omega)
    (fun v => by rw [degreeInto_induce];have := dense v.val v.property;omega)
    rows (fun i => (cols i).trans (by omega)) (by rwa [amt]) (by rwa [support])
  exact glue f

end Conformability
