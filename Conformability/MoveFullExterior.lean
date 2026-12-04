import Conformability.ExpandedCoreGeometry
import Conformability.FullShoreCutTest
import Conformability.CoreBoundaryMove

namespace Conformability.CrossingSelection
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] [dv : DecidableEq V] (G : SimpleGraph V) [dg : DecidableRel G.Adj]

set_option maxHeartbeats 650000 in
/-- Move the full exceptional vertices with too few neighbors in either
shore. All deficient vertices keep their original shore membership, and
every full vertex left outside has at least t neighbors in each enlarged shore. -/
theorem move_full_exterior (D a t : ℕ) (A B Y : Finset V) (ab : Disjoint A B)
    (away : Disjoint (A∪B) Y) (cover : A∪B∪Y=univ) (ys : Y.card≤a) (cap : ∀ v, G.degree v≤D)
    (fit : 2*t+a≤D) (left : ∀ v∈A, D≤degreeInto G A v+a) (right : ∀ v∈B, D≤degreeInto G B v+a)
    (fullB : ∀ v∈B, G.degree v=D) :
    ∃ L R E : Finset V, A⊆L ∧ B⊆R ∧ E⊆Y ∧ Disjoint L R ∧ Disjoint (L∪R) E ∧ L∪R∪E=univ ∧
      (∀ v∈L, D≤degreeInto G L v+(a+t)) ∧ (∀ v∈R, D≤degreeInto G R v+(a+t)) ∧
      (∀ v∈R, G.degree v=D) ∧ (L.filter (fun v => G.degree v<D))=A.filter (fun v => G.degree v<D) ∧
      ShoreCount.lost G D L=ShoreCount.lost G D A ∧
      ∀ v∈E, G.degree v=D → t≤(G.neighborFinset v∩L).card ∧ t≤(G.neighborFinset v∩R).card := by
  classical
  have vd : dv=Classical.decEq V := Subsingleton.elim _ _
  have gd : dg=Classical.decRel G.Adj := Subsingleton.elim _ _
  subst dv;subst dg
  let Z := Y.filter (fun v => G.degree v<D)
  have size (W : Finset V) (v : V) : (G.neighborFinset v∩W).card=degreeInto G W v := by
    unfold degreeInto;congr 1;ext w;simp [and_comm]
  obtain ⟨L,R,T,al,br,ty,lr,lE,rE,_,part,dl,dr,survive⟩ :=
    enlarge_small_deficiency_cores (G:=G) D a t 0 A B Y Z ab (away.mono_left subset_union_left)
      (away.mono_left subset_union_right) (filter_subset ..) cover ys cap
      (fun v hv => by
        obtain ⟨vy,no⟩ := mem_sdiff.mp hv
        have h : ¬G.degree v<D := fun d => no (mem_filter.mpr ⟨vy,d⟩)
        omega)
      (by omega) (fun v hv => by rw [size];exact left v hv) (fun v hv => by rw [size];exact right v hv)
  let E := Z∪T
  have every (v) : v∈A∪B∪Y := cover ▸ mem_univ v
  have added (W X L' R' : Finset V) (wx : W∪X=A∪B) (out : Disjoint L' E) (cross : Disjoint L' R') (xr : X⊆R')
      (v) (vl : v∈L') (vw : v∉W) : G.degree v=D := by
    have vy : v∈Y := (mem_union.mp (every v)).resolve_left (fun orig => by
      rw [←wx] at orig
      exact Finset.disjoint_left.mp cross vl (xr ((mem_union.mp orig).resolve_left vw)))
    have hd : ¬G.degree v<D := fun d => Finset.disjoint_left.mp out vl (mem_union_left _ (mem_filter.mpr ⟨vy,d⟩))
    exact Nat.le_antisymm (cap v) (by omega)
  have fullL := added A B L R rfl lE lr br
  have fullR := added B A R L (union_comm ..) rE lr.symm al
  have inner (W Q : Finset V) (wq : W⊆Q) (orig : ∀ v∈W, D≤degreeInto G W v+a)
      (newFull : ∀ v∈Q, v∉W → G.degree v=D) (outer : ∀ v∈Q, (G.neighborFinset v\Q).card≤a+t) (v) (vq : v∈Q) :
      D≤degreeInto G Q v+(a+t) := by
    by_cases vw : v∈W
    · have h : degreeInto G W v≤degreeInto G Q v := card_le_card (filter_subset_filter _ wq)
      have := orig v vw;omega
    · have n := card_sdiff_add_card_inter (G.neighborFinset v) Q
      rw [size,G.card_neighborFinset_eq_degree,newFull v vq vw] at n
      have := outer v vq;omega
  refine ⟨L,R,E,al,br,union_subset (filter_subset ..) ty,lr,disjoint_union_left.mpr ⟨lE,rE⟩,part,
    inner A L al left fullL dl,inner B R br right fullR dr,fun v hv => ?_,?_,?_,?_⟩
  · by_cases vb : v∈B
    · exact fullB v vb
    · exact fullR v hv vb
  · ext v
    simp only [mem_filter]
    constructor
    · rintro ⟨vl,d⟩
      exact ⟨by by_contra no;have := fullL v vl no;omega,d⟩
    · exact fun ⟨va,d⟩ => ⟨al va,d⟩
  · exact (sum_subset al (fun v vl va => by rw [fullL v vl va,Nat.sub_self])).symm
  · intro v ve full
    have vt := (mem_union.mp ve).resolve_left (fun vz => by have := (mem_filter.mp vz).2;omega)
    obtain ⟨a',b'⟩ := survive v vt
    exact ⟨a'.trans (card_le_card (inter_subset_inter_left al)),b'.trans (card_le_card (inter_subset_inter_left br))⟩

end Conformability.CrossingSelection
