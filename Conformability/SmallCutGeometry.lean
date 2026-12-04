import Conformability.MissingCutGraph

/-! Locating the exceptional stars and bounding the internal-edge load for §6 Step 2. -/

namespace Conformability.BipartiteAuxiliary

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable def imperfectStars (A : Finset V) : Finset V :=
  Aᶜ.filter fun v => 0 < (missingGraph G A).degree v

/-- Each incomplete vertex on the smaller shore accounts for a different
missing crossing edge. All remaining vertices of that shore have exactly A
as their neighborhood. -/
theorem small_cut_geometry (A : Finset V) (D m : ℕ) (size : A.card=D) (cap : ∀ v,G.degree v ≤ D)
    (missing : edgeCutSize G A+m=A.card*Aᶜ.card) :
    let T := imperfectStars G A
    T ⊆ Aᶜ ∧ T.card ≤ m ∧
      ∀ y ∈ Aᶜ \ T, G.neighborFinset y=A ∧ G.degree y=D := by
  intro T
  let M := missingGraph G A
  have num := missing_edge_count G A
  have count : M.edgeFinset.card=m := by change M.edgeFinset.card+_=_ at num; omega
  have witness (x : T) : ∃ v, M.Adj x.val v := by
    have d := (mem_filter.mp x.property).2
    change 0 < M.degree x.val at d
    rw [← M.card_neighborFinset_eq_degree] at d
    obtain ⟨v,hv⟩ := card_pos.mp d
    exact ⟨v,(M.mem_neighborFinset _ _).mp hv⟩
  let other (x : T) := (witness x).choose
  have adj (x : T) := (witness x).choose_spec
  let e (x : T) : M.edgeSet := ⟨s(x.val,other x),adj x⟩
  have opposite (x : T) : other x ∈ A := by
    have out := mem_compl.mp (mem_filter.mp x.property).1
    have different := (show ¬(x.val ∈ A ↔ other x ∈ A) from (adj x).2)
    by_contra no
    exact different ⟨fun h => (out h).elim,fun h => (no h).elim⟩
  have inj : Function.Injective e := by
    intro x y he
    have hh := congrArg Subtype.val he
    rcases (Sym2.eq_iff.mp hh) with l|r
    · exact Subtype.ext l.1
    · exact ((mem_compl.mp (mem_filter.mp x.property).1) (r.1.symm ▸ opposite y)).elim
  have numT := Fintype.card_le_of_injective e inj
  rw [Fintype.card_coe,M.card_edgeSet,count] at numT
  refine ⟨filter_subset _ _,numT,?_⟩
  intro y hy
  obtain ⟨yb,off⟩ := mem_sdiff.mp hy
  have no : M.degree y=0 := by
    by_contra! h
    exact off (mem_filter.mpr ⟨yb,by change 0 < M.degree y; omega⟩)
  have incl : A ⊆ G.neighborFinset y := by
    intro x hx
    by_contra hb
    have a : M.Adj y x := ⟨fun edge => hb ((G.mem_neighborFinset y x).mpr edge),
      fun iff => (mem_compl.mp yb) (iff.mpr hx)⟩
    have pos := card_pos.mpr (show (M.neighborFinset y).Nonempty from ⟨x,(M.mem_neighborFinset y x).mpr a⟩)
    rw [M.card_neighborFinset_eq_degree,no] at pos
    omega
  have sz := cap y
  have eq := eq_of_subset_of_card_le incl (by rw [G.card_neighborFinset_eq_degree,size]; exact sz)
  exact ⟨eq.symm,(G.card_neighborFinset_eq_degree y).symm.trans ((congrArg Finset.card eq.symm).trans size)⟩

/-- Missing-edge degrees at two vertices of the same shore sum to at most m. -/
theorem same_shore_missing_degrees (A : Finset V) (m : ℕ) (missing : edgeCutSize G A+m=A.card*Aᶜ.card)
    (x y : V) (distinct : x ≠ y) (same : x ∈ A ↔ y ∈ A) :
    (missingGraph G A).degree x+(missingGraph G A).degree y ≤ m := by
  let M := missingGraph G A
  have count := missing_edge_count G A
  have sep : Disjoint (M.incidenceFinset x) (M.incidenceFinset y) := by
    apply Finset.disjoint_left.mpr
    intro e hx hy
    have key := (Sym2.mem_and_mem_iff distinct).mp
      ⟨(M.mem_incidenceFinset.mp hx).2,(M.mem_incidenceFinset.mp hy).2⟩
    have he := M.incidenceFinset_subset x hx
    rw [key] at he
    exact (M.mem_edgeFinset.mp he).2 same
  have cap := card_le_card (union_subset (M.incidenceFinset_subset x) (M.incidenceFinset_subset y))
  rw [card_union_of_disjoint sep,card_incidenceFinset_eq_degree,card_incidenceFinset_eq_degree] at cap
  change M.degree x+M.degree y ≤ m
  change M.edgeFinset.card+_=_ at count
  omega

end Conformability.BipartiteAuxiliary
