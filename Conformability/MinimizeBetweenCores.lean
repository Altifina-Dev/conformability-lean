import Conformability.SplitMarkedCore

/-! Minimize induced deficiency with B fixed inside, A fixed outside, and control both ends of each auxiliary shore edge. -/

namespace Conformability

open SimpleGraph Finset
open scoped Classical
open private count_insert count_le_degree from Conformability.CoreBoundaryMove

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem switch_neighbor_load (D : ℕ) (cap : ∀ v, G.degree v≤D) (S : Finset V) {u v : V}
    (ad : G.Adj u v) (same : u ∈ S ↔ v ∈ S) :
    boundaryLoad G D (switchCore S u) v=boundaryLoad G D S v+1 := by
  by_cases hu : u ∈ S
  · have hv := same.mp hu
    have remain : v ∈ S.erase u := mem_erase.mpr ⟨ad.ne.symm,hv⟩
    have ins := count_insert G (S.erase u) (notMem_erase u S) v
    rw [insert_erase hu,ite_eq_left ad.symm] at ins
    have bd := (count_le_degree G S v).trans (cap v)
    simp only [switchCore,hu,ite_true,boundaryLoad,ite_eq_left remain,ite_eq_left hv]
    omega
  · have hv := mt same.mpr hu
    have remain : v ∉ insert u S := by simpa [ad.ne.symm] using hv
    have ins := count_insert G S hu v
    rw [ite_eq_left ad.symm] at ins
    simpa only [switchCore,hu,ite_false,boundaryLoad,ite_eq_right remain,ite_eq_right hv] using ins

theorem minimize_between_cores (D a : ℕ) (cap : ∀ v, G.degree v≤D) (A B : Finset V) (ab : Disjoint A B)
    (left : ∀ v ∈ A, D ≤ degreeInto G A v+a) (right : ∀ v ∈ B, D ≤ degreeInto G B v+a) (small : 2*a≤D) :
    ∃ S : Finset V, B ⊆ S ∧ Disjoint A S ∧ deficiency (G.induce (S : Set V)) D ≤ B.card*a ∧
      (∀ v ∈ A ∪ B, boundaryLoad G D S v ≤ a) ∧ (∀ v, 2*boundaryLoad G D S v ≤ D) ∧
      ∀ u v, u ∉ A ∪ B → v ∉ A ∪ B → G.Adj u v → (u ∈ S ↔ v ∈ S) →
        boundaryLoad G D S u+boundaryLoad G D S v+1 ≤ D := by
  classical
  let cost (S : Finset V) := deficiency (G.induce (S : Set V)) D
  let valid (n : ℕ) := ∃ S : Finset V, B ⊆ S ∧ Disjoint A S ∧ cost S=n
  have ne : ∃ n, valid n := ⟨cost B,B,Subset.rfl,ab,rfl⟩
  obtain ⟨S,bs,dis,eq⟩ := Nat.find_spec ne
  have opt (T : Finset V) (inside : B ⊆ T) (outside : Disjoint A T) : cost S ≤ cost T :=
    eq ▸ Nat.find_min' ne ⟨T,inside,outside,rfl⟩
  have move {T : Finset V} (bt : B ⊆ T) (dt : Disjoint A T) {u : V} (free : u ∉ A ∪ B) :
      B ⊆ switchCore T u ∧ Disjoint A (switchCore T u) := by
    have unchanged {v : V} (h : v ≠ u) : v ∈ switchCore T u ↔ v ∈ T := by
      by_cases inside : u ∈ T <;> simp [switchCore,inside,h]
    refine ⟨fun v hv => (unchanged (fun eq => free (eq ▸ mem_union_right _ hv))).mpr (bt hv),?_⟩
    exact disjoint_left.mpr fun v ha h => disjoint_left.mp dt ha
      ((unchanged (fun eq => free (eq ▸ mem_union_left _ ha))).mp h)
  have fixed (v) (hv : v ∈ A ∪ B) : boundaryLoad G D S v ≤ a := by
    rcases mem_union.mp hv with aa|bb
    · have out : v ∉ S := disjoint_left.mp dis aa
      rw [boundaryLoad,ite_eq_right out]
      have both := count_le_degree G (A ∪ S) v
      have union : degreeInto G (A∪S) v=degreeInto G A v+degreeInto G S v := by
        unfold degreeInto
        rw [filter_union,card_union_of_disjoint (dis.mono (filter_subset _ _) (filter_subset _ _))]
      rw [union] at both
      have := cap v
      have := left v aa
      omega
    · rw [boundaryLoad,ite_eq_left (bs bb)]
      have mono : degreeInto G B v ≤ degreeInto G S v := card_le_card (filter_subset_filter _ bs)
      have := right v bb
      omega
  have bb : cost B ≤ B.card*a := by
    change deficiency (G.induce (B : Set V)) D ≤ B.card*a
    rw [induced_deficiency_formula]
    exact (sum_le_sum (g := fun _ => a) (fun v hv => by have := right v hv;omega)).trans (by simp)
  refine ⟨S,bs,dis,(opt B Subset.rfl ab).trans bb,fixed,?_,?_⟩
  · intro v
    by_cases h : v ∈ A ∪ B
    · have := fixed v h;omega
    · obtain ⟨i,o⟩ := move bs dis h
      have optimum := opt _ i o
      have changed := switch_core_deficiency G D cap S v
      change cost (switchCore S v)+2*boundaryLoad G D S v=cost S+D at changed
      omega
  · intro u v uf vf ad side
    obtain ⟨i,o⟩ := move bs dis uf
    obtain ⟨i',o'⟩ := move i o vf
    have minimum := opt _ i' o'
    have one := switch_core_deficiency G D cap S u
    have next := switch_core_deficiency G D cap (switchCore S u) v
    rw [switch_neighbor_load G D cap S ad side] at next
    change cost (switchCore (switchCore S u) v)+_=cost (switchCore S u)+D at next
    change cost (switchCore S u)+_=cost S+D at one
    omega

end Conformability
