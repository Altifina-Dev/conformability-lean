import Conformability.EligibleCutCrossings
import Conformability.CoreBoundaryMove
import Conformability.MarkedPathAssignment

namespace Conformability.CrossingSelection
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

noncomputable def cutPathLoad {D : ℕ} (p : Fin D → CrossingPathEdges G) (v : V) :=
  (univ.filter (fun j => (p j).Touches v)).card

/-- Each of the selected paths contributes at most three units to the
sum of the path weights. -/
theorem sum_cut_path_load {D : ℕ} (p : Fin D → CrossingPathEdges G) :
    (∑ v, cutPathLoad p v)≤3*D := by
  classical
  have count (j : Fin D) : (univ.filter (fun v => (p j).Touches v)).card≤3 := by
    obtain ⟨v,hf,hl⟩ := (p j).meet
    obtain ⟨x,eqF⟩ := Sym2.mem_iff_exists.mp hf
    obtain ⟨y,eqL⟩ := Sym2.mem_iff_exists.mp hl
    have sub : univ.filter (fun z => (p j).Touches z)⊆{v,x,y} := by
      intro z hz
      have h := (mem_filter.mp hz).2
      rcases h with f|l
      · rw [eqF,Sym2.mem_iff] at f;simp only [mem_insert,mem_singleton];tauto
      · rw [eqL,Sym2.mem_iff] at l;simp only [mem_insert,mem_singleton];tauto
    exact (card_le_card sub).trans card_le_three
  have row (v : V) : cutPathLoad p v=∑ j, if (p j).Touches v then 1 else 0 := by rw [←card_filter];rfl
  simp_rw [row];rw [sum_comm]
  have col (j : Fin D) : (∑ v, if (p j).Touches v then 1 else 0)≤3 := by rw [←card_filter];exact count j
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm] using sum_le_sum (s:=univ) (fun j _ => col j)

set_option maxHeartbeats 850000 in
/-- Minimize the auxiliary edge count after choosing the paths. All
vertices on a path belong to the minimizing inner set and have auxiliary
degree at most 2a. This gives the weighted incidence estimate 6aD. -/
theorem minimize_with_cut_paths [DecidableEq V] [DecidableRel G.Adj] {D a : ℕ}
    (cap : ∀ v, G.degree v≤D) (order : Fintype.card V≤2*D) (light : 4*a<D)
    (A B Y T : Finset V) (part : A∪B∪Y=univ) (ys : Y.card≤a)
    (left : ∀ v∈A, D≤degreeInto G A v+a) (right : ∀ v∈B, D≤degreeInto G B v+a)
    (full : ∀ v∈T, D≤G.degree v+a) (p : Fin D → CrossingPathEdges G)
    (inside : ∀ j v, (p j).Touches v → v∈A∪B∪T) :
    ∃ S : Finset V, A∪B⊆S ∧ deficiency (G.induce (S : Set V)) D≤2*a*D ∧
      (∀ v, 2*boundaryLoad G D S v≤D) ∧
      (∀ j v, (p j).Touches v → v∈S ∧ boundaryLoad G D S v≤2*a) ∧
      (∑ v, boundaryLoad G D S v*cutPathLoad p v)≤6*a*D := by
  classical
  let W := A∪B
  let cost (s : Finset V) := deficiency (G.induce (s : Set V)) D
  let valid (n : ℕ) := ∃ S : Finset V, W⊆S ∧ cost S=n
  have ne : ∃ n, valid n := ⟨cost W,W,Subset.rfl,rfl⟩
  obtain ⟨S,inc,eq⟩ := Nat.find_spec ne
  have opt (s : Finset V) (hs : W⊆s) : cost S≤cost s := eq ▸ Nat.find_min' ne ⟨s,hs,rfl⟩
  have core (v) (hv : v∈W) : D≤degreeInto G W v+a := by
    have mono (K : Finset V) (kin : K⊆W) : degreeInto G K v≤degreeInto G W v := card_le_card (filter_subset_filter _ kin)
    rcases mem_union.mp hv with h|h
    · exact (left v h).trans (Nat.add_le_add_right (mono _ subset_union_left) _)
    · exact (right v h).trans (Nat.add_le_add_right (mono _ subset_union_right) _)
  have costW : cost W≤W.card*a := by
    change deficiency (G.induce (W : Set V)) D≤_
    rw [induced_deficiency_formula]
    simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using sum_le_sum (s:=W) (fun v hv => (show D-degreeInto G W v≤a by have := core v hv;omega))
  have small := (opt W Subset.rfl).trans (costW.trans (Nat.mul_le_mul_right a (W.card_le_univ.trans order)))
  have protectedLoad (v) (hv : v∈W) : boundaryLoad G D S v≤a := by
    rw [boundaryLoad,ite_eq_left (inc hv)]
    have mono : degreeInto G W v≤degreeInto G S v := card_le_card (filter_subset_filter _ inc)
    have := core v hv;omega
  have bounded (v : V) : 2*boundaryLoad G D S v≤D := by
    by_cases inW : v∈W
    · have := protectedLoad v inW;omega
    have fit : W⊆switchCore S v := by
      intro w hw
      have ne : w≠v := fun eq => inW (eq ▸ hw)
      have hs := inc hw
      by_cases vv : v∈S <;> simp [switchCore,vv,hs,ne]
    have better := opt _ fit
    have d := switch_core_deficiency G D cap S v
    change cost (switchCore S v)+2*boundaryLoad G D S v=cost S+D at d
    omega
  have live (j v) (hv : (p j).Touches v) : v∈S ∧ boundaryLoad G D S v≤2*a := by
    rcases mem_union.mp (inside j v hv) with inW|vt
    · exact ⟨inc inW,(protectedLoad v inW).trans (by omega)⟩
    have sub : G.neighborFinset v⊆S.filter (G.Adj v)∪Y := by
      intro w hw
      have side := (part ▸ mem_univ w : w∈A∪B∪Y)
      rcases mem_union.mp side with ww|wy
      · exact mem_union_left _ (mem_filter.mpr ⟨inc ww,(G.mem_neighborFinset _ _).mp hw⟩)
      · exact mem_union_right _ wy
    have count := (card_le_card sub).trans (card_union_le ..)
    rw [G.card_neighborFinset_eq_degree] at count
    change G.degree v≤degreeInto G S v+Y.card at count
    have := full v vt
    have h := bounded v
    by_cases vs : v∈S
    · exact ⟨vs,by rw [boundaryLoad,ite_eq_left vs];omega⟩
    · rw [boundaryLoad,ite_eq_right vs] at h;omega
  refine ⟨S,inc,small.trans_eq (by ring),bounded,live,?_⟩
  have point (v : V) : boundaryLoad G D S v*cutPathLoad p v≤(2*a)*cutPathLoad p v := by
    by_cases zero : cutPathLoad p v=0
    · simp [zero]
    have witness := card_pos.mp (Nat.pos_of_ne_zero zero)
    obtain ⟨j,hj⟩ := witness
    exact Nat.mul_le_mul_right _ (live j v (mem_filter.mp hj).2).2
  calc (∑ v, boundaryLoad G D S v*cutPathLoad p v)≤∑ v, (2*a)*cutPathLoad p v := sum_le_sum (fun v _ => point v)
       _=(2*a)*(∑ v, cutPathLoad p v) := (mul_sum ..).symm
       _≤(2*a)*(3*D) := Nat.mul_le_mul_left _ (sum_cut_path_load p)
       _=6*a*D := by ring
end Conformability.CrossingSelection
