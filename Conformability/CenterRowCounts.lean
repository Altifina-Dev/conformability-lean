import Conformability.FixedCenterEdges
import Conformability.MaximumCutDeficits

/-! Identifying the physical upper-transfer row sizes with original graph degrees in §6. -/

namespace Conformability.BipartiteAuxiliary

open Finset SimpleGraph ExceptionalEdges
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private def originalEdge (D : ℕ) (u v : V) : Sym2 (Vertex G D) := s(Sum.inl u,Sum.inl v)

omit [DecidableEq V] in
private theorem originalEdge_injective (D : ℕ) (u : V) : Function.Injective (originalEdge G D u) := by
  intro v t eq
  have h : v = t ∨ u = t ∧ v = u := by simpa [originalEdge,Sym2.eq_iff] using eq
  exact h.elim id fun p => p.2.trans p.1

private theorem fixed_internal (A U : Finset V) (D : ℕ) (z : Option V) (x y : V)
    (adj : G.Adj x y) (hx : x ∈ U) (hy : y ∈ U) (same : x ∈ A ↔ y ∈ A) :
    originalEdge G D x y ∈ ownFixed G A U D z x \ crossFixed G A U D z x := by
  let e := originalEdge G D x y
  let J := graph G A U D
  let C := exceptional G U D
  have pos : centerWeight G A D x e = 2 := by
    by_cases h : x ∈ A
    · simp [e,originalEdge,centerWeight,ownSign,signedEdge,sign,h,same.mp h]
    · have h' : y ∉ A := fun a => h (same.mpr a)
      simp [e,originalEdge,centerWeight,ownSign,signedEdge,sign,h,h']
  have edge : e ∈ J.edgeFinset := J.mem_edgeFinset.mpr (show keep G A U x y from ⟨adj,Or.inl hx⟩)
  have both : e ∈ inner J C := by
    refine mem_filter.mpr ⟨edge,?_⟩
    intro v hv
    rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hv) with rfl|rfl
    · exact mem_map.mpr ⟨x,hx,rfl⟩
    · exact mem_map.mpr ⟨y,hy,rfl⟩
  have inc : e ∈ J.incidenceFinset (.inl x) := J.mem_incidenceFinset.mpr
    ⟨J.mem_edgeFinset.mp edge,Sym2.mem_iff.mpr (Or.inl rfl)⟩
  have side : e ∈ fixedFirst G A U D z ↔ x ∈ A := by
    by_cases h : x ∈ A
    · have w : signedEdge (sign G A ∅ D) e = 2 := by simpa [centerWeight,ownSign,h] using pos
      simpa [fixedFirst,w,h] using both
    · have w : signedEdge (sign G A ∅ D) e = -2 := by
        simpa [centerWeight,ownSign,h,neg_eq_iff_eq_neg] using pos
      simp [fixedFirst,w,h]
  change e ∈ ownFixed G A U D z x \ crossFixed G A U D z x
  exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_inter.mpr ⟨inc,both⟩,side⟩,
    fun h => by have zero : centerWeight G A D x e = 0 := (mem_filter.mp h).2; omega⟩

/-- The noncrossing own fixed edges and the free internal edges are exactly the
original internal edges at this exceptional vertex. -/
theorem center_internal_count (A U : Finset V) (D : ℕ) (z : Option V) (x : V) (hx : x ∈ U) :
    (ownFixed G A U D z x).card + (internalRow G A U D x).card =
      ((G.neighborFinset x).filter (fun v => (x ∈ A ↔ v ∈ A))).card + (crossFixed G A U D z x).card := by
  let J := graph G A U D
  let C := exceptional G U D
  let S := ownFixed G A U D z x
  let K := crossFixed G A U D z x
  let T := internalRow G A U D x
  let N := (G.neighborFinset x).filter (fun v => x ∈ A ↔ v ∈ A)
  have eq : (S \ K) ∪ T = N.image (originalEdge G D x) := by
    ext e
    constructor
    · intro h
      obtain ⟨inc,nz⟩ : e ∈ J.incidenceFinset (.inl x) ∧ centerWeight G A D x e ≠ 0 := by
        rcases mem_union.mp h with fixed | he
        · have hs := (mem_sdiff.mp fixed).1
          have out := (mem_sdiff.mp fixed).2
          exact ⟨(mem_inter.mp (mem_filter.mp hs).1).1,fun v => out (mem_filter.mpr ⟨hs,v⟩)⟩
        · have w := (mem_filter.mp he).2
          exact ⟨(mem_sdiff.mp (mem_filter.mp he).1).1,by omega⟩
      obtain ⟨y,rfl⟩ := Sym2.mem_iff_exists.mp (J.mem_incidenceFinset.mp inc).2
      rcases y with v|y
      · have adj := (J.mem_incidenceFinset.mp inc).1
        change keep G A U x v at adj
        refine mem_image.mpr ⟨v,mem_filter.mpr ⟨(G.mem_neighborFinset x v).mpr adj.1,?_⟩,rfl⟩
        by_cases a : x ∈ A <;> by_cases b : v ∈ A <;> simp_all [centerWeight,ownSign,signedEdge,sign]
      · rcases mem_union.mp h with fixed|he
        · have key := (mem_filter.mp (mem_sdiff.mp fixed).1).1
          have both := (mem_filter.mp (mem_inter.mp key).2).2
          have outside := both (Sym2.mem_toFinset.mpr (Sym2.mem_iff.mpr (Or.inr rfl)))
          simp [exceptional] at outside
        · have w := (mem_filter.mp he).2
          by_cases a : x ∈ A <;> simp [centerWeight,ownSign,signedEdge,sign,a] at w
    · intro h
      obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      obtain ⟨xy,same⟩ := mem_filter.mp hy
      by_cases ey : y ∈ U
      · exact mem_union_left _ (fixed_internal G A U D z x y ((G.mem_neighborFinset x y).mp xy) hx ey same)
      · apply mem_union_right
        have edge : J.Adj (.inl x) (.inl y) := ⟨(G.mem_neighborFinset x y).mp xy,Or.inl hx⟩
        apply mem_filter.mpr
        refine ⟨mem_sdiff.mpr ⟨J.mem_incidenceFinset.mpr ⟨edge,Sym2.mem_iff.mpr (Or.inl rfl)⟩,?_⟩,?_⟩
        · intro inside
          have yy := (mem_filter.mp inside).2 (Sym2.mem_toFinset.mpr (Sym2.mem_iff.mpr (Or.inr rfl)))
          exact ey (by simpa [C,exceptional] using yy)
        · by_cases a : x ∈ A
          · simp [originalEdge,centerWeight,ownSign,signedEdge,sign,a,same.mp a]
          · have b : y ∉ A := fun h => a (same.mpr h)
            simp [originalEdge,centerWeight,ownSign,signedEdge,sign,a,b]
  have dis : Disjoint (S \ K) T := Finset.disjoint_left.mpr fun _ l r =>
    (mem_sdiff.mp (mem_filter.mp r).1).2 (mem_inter.mp (mem_filter.mp (mem_sdiff.mp l).1).1).2
  have sub : K ⊆ S := filter_subset _ _
  have cnt := congrArg Finset.card eq
  rw [card_union_of_disjoint dis,card_image_of_injective _ (originalEdge_injective G D x)] at cnt
  have split := card_sdiff_add_card_eq_card sub
  change S.card+T.card = N.card+K.card
  omega

/-- The non-dummy weight-one edges at an exceptional center are exactly its
private leaves, one for each unit of original degree deficiency. -/
theorem center_private_count (A U : Finset V) (D : ℕ) (x : V) :
    (privateRow G A U D x).card = D-G.degree x := by
  let J := graph G A U D
  let C := exceptional G U D
  let leaf (i : Fin (D-G.degree x)) : Sym2 (Vertex G D) := s(Sum.inl x,Sum.inr (Sum.inr ⟨x,i⟩))
  have inj : Function.Injective leaf := by
    intro i j h
    simpa [leaf,Sym2.eq_iff] using h
  have eq : privateRow G A U D x = univ.image leaf := by
    ext e
    constructor
    · intro he
      obtain ⟨free',one⟩ := mem_filter.mp he
      obtain ⟨notDummy,free⟩ := mem_erase.mp free'
      have inc := J.mem_incidenceFinset.mp (mem_sdiff.mp free).1
      obtain ⟨y,rfl⟩ := Sym2.mem_iff_exists.mp inc.2
      rcases y with v|z|⟨v,i⟩
      · by_cases a : x ∈ A <;> by_cases b : v ∈ A <;> simp [centerWeight,ownSign,signedEdge,sign,a,b] at one
      · exact (notDummy (by cases z; rfl)).elim
      · have val : v=x := inc.1
        subst v
        exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
    · intro he
      obtain ⟨i,_,rfl⟩ := mem_image.mp he
      have adj : J.Adj (.inl x) (.inr (.inr ⟨x,i⟩)) := rfl
      have edge : leaf i ∈ J.incidenceFinset (.inl x) :=
        J.mem_incidenceFinset.mpr ⟨adj,Sym2.mem_iff.mpr (Or.inl rfl)⟩
      have out : leaf i ∉ inner J C := by
        intro h
        have right := (mem_filter.mp h).2 (Sym2.mem_toFinset.mpr
          (Sym2.mem_iff.mpr (Or.inr rfl) : (Sum.inr (Sum.inr ⟨x,i⟩):Vertex G D) ∈ leaf i))
        simp [C,exceptional] at right
      refine mem_filter.mpr ⟨mem_erase.mpr ⟨by simp [leaf,zEdge],mem_sdiff.mpr ⟨edge,out⟩⟩,?_⟩
      by_cases a : x ∈ A <;> simp [leaf,centerWeight,ownSign,signedEdge,sign,a]
  rw [eq,card_image_of_injective _ inj,card_univ,Fintype.card_fin]

/-- Initial fixed-own, free private, and free internal counts at the center give
the true crossing deficit plus its own assigned exceptional crossing count. -/
theorem center_initial_count (A U : Finset V) (D : ℕ) (z : Option V) (x : V) (hx : x ∈ U)
    (cap : G.degree x ≤ D) :
    (ownFixed G A U D z x).card+(privateRow G A U D x).card+(internalRow G A U D x).card =
      (D-(crossNeighbors G A x).card)+(crossFixed G A U D z x).card := by
  rw [center_private_count]
  have int := center_internal_count G A U D z x hx
  have split := card_filter_add_card_filter_not (s := G.neighborFinset x) (fun v => x ∈ A ↔ v ∈ A)
  change _ + (crossNeighbors G A x).card = _ at split
  rw [G.card_neighborFinset_eq_degree] at split
  omega

end Conformability.BipartiteAuxiliary
