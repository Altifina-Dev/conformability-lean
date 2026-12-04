import Conformability.MarkedCrossingAllocation

namespace Conformability.CrossingSelection
open SimpleGraph Finset
open scoped Classical

variable {V C I : Type*} [Fintype V] [Fintype C] [Fintype I] {G : SimpleGraph V}

noncomputable def classPaths (P : I → CrossingPathEdges G) (c : V → C) (l : C) :=
  univ.filter (fun j => ∃ v, (P j).Touches v ∧ c v=l)

noncomputable def markedLabels (P : I → CrossingPathEdges G) (c : V → C) :=
  univ.filter (fun l => Fintype.card I < 9*(classPaths P c l).card)

/-- Each original path meets at most three color classes. Thus at most
27 labels meet more than one ninth of the old paths. -/
theorem markedLabels_card (P : I → CrossingPathEdges G) (c : V → C) : (markedLabels P c).card≤27 := by
  classical
  let L := markedLabels P c
  have row (j : I) : (univ.filter (fun l => j∈classPaths P c l)).card≤3 := by
    have eq : univ.filter (fun l => j∈classPaths P c l)=(touchedVertices (P j)).image c := by
      ext l;simp [classPaths,touchedVertices]
    rw [eq];exact card_image_le.trans (touchedVertices_card_le_three _)
  have hits (l : C) : (classPaths P c l).card=∑ j, if j∈classPaths P c l then 1 else 0 := by
    rw [←card_filter];congr 1;ext;simp
  have mass : (∑ l, (classPaths P c l).card)≤3*Fintype.card I := by
    simp_rw [hits];rw [sum_comm]
    have low (j : I) : (∑ l, if j∈classPaths P c l then 1 else 0)≤3 := by rw [←card_filter];exact row j
    simpa [Nat.mul_comm] using sum_le_sum (s:=univ) (fun j _ => low j)
  have sum := sum_le_sum (s:=L) (fun l hl => (show Fintype.card I+1≤9*(classPaths P c l).card from
    (mem_filter.mp hl).2))
  rw [sum_const,Nat.nsmul_eq_mul,←mul_sum] at sum
  have sub : (∑ l∈L, (classPaths P c l).card)≤3*Fintype.card I :=
    (sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _).trans mass
  by_contra! h
  change 27<L.card at h
  have := Nat.mul_le_mul_right (Fintype.card I+1) (show 28≤L.card by omega)
  nlinarith

/-- Count the original paths forbidden by a small extra exclusion set.
The bound persists on any subfamily of ordinary paths. -/
theorem forbidden_ordinary_paths (P : I → CrossingPathEdges G) (c : V → C) (l : C)
    (X : Finset V) (r : ℕ) (load : ∀ v∈X, (univ.filter (fun j => (P j).Touches v)).card ≤ r)
    (U : Finset I) (ordinary : l ∉ markedLabels P c) :
    9*(U.filter (fun j => ∃ v, (P j).Touches v ∧ (c v=l ∨ v∈X))).card ≤
      Fintype.card I+9*X.card*r := by
  classical
  let occ (v : V) := univ.filter (fun j => (P j).Touches v)
  have sub : U.filter (fun j => ∃ v, (P j).Touches v ∧ (c v=l ∨ v∈X))
      ⊆ classPaths P c l ∪ X.biUnion occ := by
    intro j hj
    obtain ⟨v,hv,hl|hx⟩ := (mem_filter.mp hj).2
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,v,hv,hl⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨v,hx,mem_filter.mpr ⟨mem_univ _,hv⟩⟩)
  have b := (card_le_card sub).trans (card_union_le ..)
  have t := (card_biUnion_le (s:=X) (t:=occ)).trans (sum_le_sum load)
  simp only [sum_const,Nat.nsmul_eq_mul] at t
  have n : 9*(classPaths P c l).card ≤ Fintype.card I := by simpa [markedLabels] using ordinary
  nlinarith

/-- A path forbids at most three times the local palette loss. -/
theorem forbidden_on_one_path (p : CrossingPathEdges G) (forbid : V → Finset C)
    (f : ℕ) (local' : ∀ v, p.Touches v → (forbid v).card≤f) :
    (univ.filter (fun l => ∃ v, p.Touches v ∧ l∈forbid v)).card≤3*f := by
  classical
  have eq : univ.filter (fun l => ∃ v, p.Touches v ∧ l∈forbid v)=(touchedVertices p).biUnion forbid := by
    ext l;simp [touchedVertices]
  rw [eq]
  have sum := (card_biUnion_le (s:=touchedVertices p) (t:=forbid)).trans (sum_le_sum
    (fun v hv => local' v (mem_filter.mp hv).2))
  simp only [sum_const,Nat.nsmul_eq_mul] at sum
  exact sum.trans (Nat.mul_le_mul_right f (touchedVertices_card_le_three _))

/-- The extra marked crossings add at most one to every vertex load. -/
theorem combined_vertex_load {L : Type*} [Fintype L] (P : I → CrossingPathEdges G) (U : Finset I)
    (Q : L → CrossingPathEdges G) (dis : ∀ x y, x≠y → Disjoint (touchedVertices (Q x)) (touchedVertices (Q y)))
    (v : V) (r : ℕ) (load : (univ.filter (fun j => (P j).Touches v)).card ≤ r) :
    (univ.filter (fun j : U ⊕ L => (Sum.elim (fun t : U => P t.val) Q j).Touches v)).card≤r+1 := by
  classical
  have l : (univ.filter (fun j : U => (P j.val).Touches v)).card ≤ r := by
    let x := univ.filter (fun j : U => (P j.val).Touches v)
    have sub : x.map (Function.Embedding.subtype (·∈U)) ⊆ univ.filter (fun j => (P j).Touches v) := by
      intro j hj;obtain ⟨w,hw,rfl⟩ := mem_map.mp hj
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hw).2⟩
    exact (card_map _).symm.le.trans ((card_le_card sub).trans load)
  have m : (univ.filter (fun j => (Q j).Touches v)).card≤1 := card_le_one.mpr fun x hx y hy => by
    by_contra ne
    exact Finset.disjoint_left.mp (dis x y ne)
      (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩) (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2⟩)
  rw [card_filter,Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr]
  rw [card_filter] at l m
  exact Nat.add_le_add l m

/-- Vertices of the intersection graph are chosen crossings, and adjacency
means two different paths meet. Its degree is bounded by the three local
loads on the vertices of each crossing. -/
noncomputable def intersectionGraph (P : I → CrossingPathEdges G) : SimpleGraph I where
  Adj j k := j≠k ∧ ∃ v, (P j).Touches v ∧ (P k).Touches v
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.elim (fun v t => ⟨v,t.2,t.1⟩)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem intersectionGraph_degree (P : I → CrossingPathEdges G) (j : I) (r : ℕ)
    (load : ∀ v, (P j).Touches v → (univ.filter (fun k => (P k).Touches v)).card≤r) :
    (intersectionGraph P).degree j≤3*r := by
  classical
  let occ (v : V) := univ.filter (fun k => (P k).Touches v)
  let Z := touchedVertices (P j)
  have sub : (intersectionGraph P).neighborFinset j ⊆ Z.biUnion occ := by
    intro k hk
    obtain ⟨_,v,vj,vk⟩ := ((intersectionGraph P).mem_neighborFinset j k).mp hk
    exact mem_biUnion.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,vj⟩,mem_filter.mpr ⟨mem_univ _,vk⟩⟩
  have sum := (card_biUnion_le (s:=Z) (t:=occ)).trans
    (sum_le_sum (fun v hv => load v (mem_filter.mp hv).2))
  rw [←card_neighborFinset_eq_degree]
  simp only [sum_const,Nat.nsmul_eq_mul] at sum
  exact (card_le_card sub).trans (sum.trans (Nat.mul_le_mul_right _ (touchedVertices_card_le_three _)))
end Conformability.CrossingSelection
