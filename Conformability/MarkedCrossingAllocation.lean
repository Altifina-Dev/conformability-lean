import Conformability.MarkedCrossingGeometry

namespace Conformability.CrossingSelection
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {A B : Finset V}

noncomputable def touchedVertices (p : CrossingPathEdges G) := univ.filter p.Touches

theorem touchedVertices_card_le_three (p : CrossingPathEdges G) : (touchedVertices p).card≤3 := by
  classical
  obtain ⟨v,h₁,h₂⟩ := p.meet
  obtain ⟨x,one⟩ := Sym2.mem_iff_exists.mp h₁
  obtain ⟨y,two⟩ := Sym2.mem_iff_exists.mp h₂
  have sub : touchedVertices p ⊆ {v,x,y} := by
    intro w hw
    have h := (mem_filter.mp hw).2
    change w∈p.first.val ∨ w∈p.last.val at h
    rw [one,two] at h
    rcases h with g|g <;> rcases Sym2.mem_iff.mp g with rfl|rfl <;> simp
  exact (card_le_card sub).trans ((card_insert_le _ _).trans (by have := card_le_two (a:=x) (b:=y);omega))

private theorem allocate_marked {C : Type*} (ban : C → Finset V) (stock : ℕ)
    (n : ℕ) (F : Family G A B n)
    (available : ∀ l (D : Finset V), D.card≤3*stock →
      ∃ p : MarkedCrossing G A B, Disjoint (touchedVertices p.path) (ban l∪D) ∧
        (univ.filter fun j => ∃ e, p.path.Uses e ∧ (F.path j).Uses e).card≤1) :
    ∀ k≤stock, ∀ lab : Fin k → C, ∃ p : Fin k → MarkedCrossing G A B,
      (∀ j, Disjoint (touchedVertices (p j).path) (ban (lab j)) ∧
        (univ.filter fun i => ∃ e, (p j).path.Uses e ∧ (F.path i).Uses e).card≤1) ∧
      ∀ j k, j≠k → Disjoint (touchedVertices (p j).path) (touchedVertices (p k).path) := by
  classical
  intro k
  induction k with
  | zero =>
    intro _ _
    exact ⟨fun j => j.elim0,fun j => j.elim0,fun j => j.elim0⟩
  | succ k ih =>
    intro limit lab
    obtain ⟨p,old,distinct⟩ := ih (by omega) (fun j => lab j.succ)
    let D := univ.biUnion (fun j => touchedVertices (p j).path)
    have size : D.card≤3*stock := by
      have mass := card_biUnion_le (s:=univ) (t:=fun j => touchedVertices (p j).path)
      have bound := sum_le_sum (s:=univ) (fun j _ => touchedVertices_card_le_three (p j).path)
      simp only [sum_const,Nat.nsmul_eq_mul,card_univ,Fintype.card_fin] at bound
      change D.card≤_ at mass
      omega
    obtain ⟨next,avoid,uses⟩ := available (lab 0) D size
    let q : Fin (k+1) → MarkedCrossing G A B := Fin.cases next p
    have away (j : Fin k) : Disjoint (touchedVertices next.path) (touchedVertices (p j).path) :=
      (disjoint_union_right.mp avoid).2.mono_right (fun v hv => mem_biUnion.mpr ⟨j,mem_univ _,hv⟩)
    refine ⟨q,?_,?_⟩
    · intro j
      cases j using Fin.cases with
      | zero => exact ⟨(disjoint_union_right.mp avoid).1,uses⟩
      | succ j => exact old j
    · intro i j ne
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact False.elim (ne rfl)
        | succ j => exact away j
      | succ i =>
        cases j using Fin.cases with
        | zero => exact (away i).symm
        | succ j => exact distinct i j (fun eq => ne (congrArg Fin.succ eq))

/-- Select marked paths and retain exactly the requested number of ordinary
paths. Choices for different marks are vertex-disjoint. The retained paths
are edge-disjoint from every marked path. -/
theorem reserve_marked_crossings {L : Type*} [Fintype L] (ban : L → Finset V)
    (n : ℕ) (F : Family G A B n) (count : Fintype.card L≤n)
    (available : ∀ l (D : Finset V), D.card≤3*Fintype.card L →
      ∃ p : MarkedCrossing G A B, Disjoint (touchedVertices p.path) (ban l∪D) ∧
        (univ.filter fun j => ∃ e, p.path.Uses e ∧ (F.path j).Uses e).card≤1) :
    ∃ (p : L → MarkedCrossing G A B) (U : Finset (Fin n)),
      U.card+Fintype.card L=n ∧ (∀ l, Disjoint (touchedVertices (p l).path) (ban l)) ∧
      (∀ l k, l≠k → Disjoint (touchedVertices (p l).path) (touchedVertices (p k).path)) ∧
      ∀ i∈U, ∀ l e, (F.path i).Uses e → ¬(p l).path.Uses e := by
  classical
  let lab := Fintype.equivFin L
  obtain ⟨q,each,diff⟩ := allocate_marked ban _ n F available _ le_rfl lab.symm
  let p (l : L) := q (lab l)
  let hit (l : L) := univ.filter (fun i => ∃ e, (p l).path.Uses e ∧ (F.path i).Uses e)
  let used := univ.biUnion hit
  have bound : used.card ≤ Fintype.card L := by
    have low := card_biUnion_le (s:=univ) (t:=hit)
    have up := sum_le_sum (s:=univ) (fun l _ => (each (lab l)).2)
    simpa [used,hit,p] using low.trans up
  have spare : n-Fintype.card L ≤ usedᶜ.card := by rw [card_compl,Fintype.card_fin];omega
  obtain ⟨U,hu,size⟩ := exists_subset_card_eq spare
  refine ⟨p,U,by omega,fun l => by simpa [p] using (each (lab l)).1,
    fun j k ne => diff _ _ (fun h => ne (lab.injective h)),?_⟩
  intro i hi l e fi pl
  exact (mem_compl.mp (hu hi)) (mem_biUnion.mpr ⟨l,mem_univ _,mem_filter.mpr ⟨mem_univ _,e,pl,fi⟩⟩)
end Conformability.CrossingSelection
