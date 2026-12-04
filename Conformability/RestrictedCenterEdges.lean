import Conformability.ListStarExtension

/-! The severely restricted center and the internal edges of the centers in Lemma 3.3. -/

namespace Conformability

open Finset SimpleGraph
open scoped Classical
open ListEdgeColoring

variable {V C : Type*} [Fintype V] [Fintype C]

def touchingCenters (G : SimpleGraph V) (A : Finset V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ (x ∈ A ∨ y ∈ A)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

def insideCenters (G : SimpleGraph V) (A : Finset V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ x ∈ A ∧ y ∈ A
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

/-- Hypotheses of Lemma 3.3. At most one vertex color and `extra v` further colors are
missing at each vertex. -/
structure StarPaletteHypotheses (G : SimpleGraph V) (P : V → Finset C)
    (extra : V → ℕ) (U : Finset V) : Prop where
  enough : ∀ v, G.degree v ≤ (P v).card
  missing : ∀ v, Fintype.card C - (P v).card ≤ 1 + extra v
  budget : (∑ v, extra v) + 3 ≤ Fintype.card C
  columns : ∀ c, (univ.filter (fun v => c ∉ P v)).card ≤ Fintype.card C / 8
  large : ∀ v, Fintype.card C/8 < extra v → v ∈ U
  room : 12*U.card + 16 ≤ Fintype.card C
  extreme : ∀ x, Fintype.card C/2 < extra x → (P x).card = G.degree x →
    ∀ c ∈ P x, ∃ y, G.Adj x y ∧ c ∈ P y

noncomputable def severeCenters (C : Type*) [Fintype C] (extra : V → ℕ) : Finset V :=
  univ.filter (fun v => Fintype.card C/2 < extra v)

noncomputable def heavyCenters (U : Finset V) (extra : V → ℕ) : Finset V :=
  U.filter (fun v => 2 ≤ extra v)

noncomputable def restrictedRows (A B : Finset C) : Finset A := univ.filter (fun c : A => c.val ∈ B)

theorem restricted_rows_missing (A B : Finset C) :
    A.card - (restrictedRows A B).card ≤ Fintype.card C - B.card := by
  classical
  let e : A ↪ C := ⟨Subtype.val,Subtype.val_injective⟩
  have align : (restrictedRows A B).map e = A ∩ B := by
    ext c
    constructor
    · intro h
      obtain ⟨a,ha,rfl⟩ := mem_map.mp h
      exact mem_inter.mpr ⟨a.property,(mem_filter.mp ha).2⟩
    · intro h
      exact mem_map.mpr ⟨⟨c,(mem_inter.mp h).1⟩,mem_filter.mpr ⟨mem_univ _,(mem_inter.mp h).2⟩,rfl⟩
  have card := congrArg Finset.card align
  rw [card_map] at card
  have union := card_union_add_card_inter A B
  have bd := card_le_univ (A ∪ B)
  omega

private theorem spent_others {b : V → ℕ} {u v : V} (uv : u ≠ v) (A : Finset V)
    (hu : u ∉ A) (hv : v ∉ A) (charge : ∀ w ∈ A, 2 ≤ b w) :
    2*A.card + b u + b v ≤ ∑ w, b w := by
  classical
  have lo : 2*A.card ≤ ∑ w ∈ A, b w := calc
    _ = ∑ _w ∈ A, 2 := by simp [Nat.mul_comm]
    _ ≤ _ := sum_le_sum charge
  have hi := sum_le_sum_of_subset_of_nonneg (f := b) (subset_univ (insert u (insert v A)))
    (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert (by simp [uv,hu]),sum_insert hv] at hi
  omega

private theorem join_free {J : SimpleGraph V} {P : V → Finset C} (p : ListEdgeColoring J P) (u v : V)
    (room : (Fintype.card C-(P u).card) + (Fintype.card C-(P v).card) + J.degree u + J.degree v <
      Fintype.card C) : ∃ c, c ∈ p.free u ∧ c ∈ p.free v := by
  classical
  have misses (w : V) : (p.free w)ᶜ.card = Fintype.card C-(P w).card + J.degree w := by
    rw [card_compl,p.free_card]
    have a := (card_le_card (p.used_subset w))
    rw [p.used_card] at a
    have := card_le_univ (P w)
    omega
  have hi := card_union_le (p.free u)ᶜ (p.free v)ᶜ
  rw [misses,misses] at hi
  have small : ((p.free u)ᶜ ∪ (p.free v)ᶜ).card < (univ : Finset C).card := by rw [card_univ]; omega
  obtain ⟨c,_,absent⟩ := exists_mem_notMem_of_card_lt_card small
  simpa only [mem_union,mem_compl,not_or,not_not] using (show ∃ c, c ∉ (p.free u)ᶜ ∪ (p.free v)ᶜ from ⟨c,absent⟩)

private theorem color_severe {G : SimpleGraph V} {P : V → Finset C} {b : V → ℕ} {U : Finset V}
    [Nonempty C] (h : StarPaletteHypotheses G P b U) :
    Nonempty (ListEdgeColoring (touchingCenters G (severeCenters C b)) P) := by
  classical
  let X := severeCenters C b
  let blank : ListEdgeColoring (⊥ : SimpleGraph V) P :=
    ⟨fun _ _ => Classical.arbitrary C,fun _ _ => rfl,fun _ _ _ a => a.elim,fun _ _ a => a.elim⟩
  by_cases ne : X.Nonempty
  · obtain ⟨v,hv⟩ := ne
    have severe : Fintype.card C/2 < b v := (mem_filter.mp hv).2
    have singleton : X = {v} := by
      ext w
      constructor
      · intro hw
        have sw : Fintype.card C/2 < b w := (mem_filter.mp hw).2
        by_contra absent
        have wv : w ≠ v := fun eq => absent (mem_singleton.mpr eq)
        have cost := spent_others (b := b) wv ∅ (by simp) (by simp) (by simp)
        simp only [card_empty,Nat.mul_zero,Nat.zero_add] at cost
        have := h.budget
        omega
      · intro hw; exact (mem_singleton.mp hw).symm ▸ hv
    let N := G.neighborFinset v
    have order : Fintype.card N = G.degree v := by
      rw [Fintype.card_coe]
      exact G.card_neighborFinset_eq_degree v
    have budget : (∑ w : N, b w.val) + b v ≤ ∑ w, b w := by
      have no : v ∉ N := G.notMem_neighborFinset_self v
      have many := sum_le_sum_of_subset_of_nonneg (f := b) (subset_univ (insert v N))
        (fun _ _ _ => Nat.zero_le _)
      rw [sum_insert no] at many
      rw [Finset.sum_coe_sort]
      omega
    let row (w : N) := restrictedRows (P v) (P w.val)
    obtain ⟨f,ok⟩ := hall_for_star_of_total_exclusions row (fun w : N => b w.val)
      (by rw [order,Fintype.card_coe]; exact h.enough v) (by
        intro w
        simpa [row] using (restricted_rows_missing (P v) (P w.val)).trans (h.missing w.val))
      (by
        have total := h.budget
        have miss := h.missing v
        have := card_le_univ (P v)
        rw [Fintype.card_coe]
        omega) (by
        intro eq c
        have full : (P v).card = G.degree v := by simpa only [order,Fintype.card_coe] using eq.symm
        obtain ⟨w,adj,allowed⟩ := h.extreme v severe full c.val c.property
        exact ⟨⟨w,(G.mem_neighborFinset v w).mpr adj⟩,mem_filter.mpr ⟨mem_univ _,allowed⟩⟩)
    let enc : N ↪ C := f.trans ⟨Subtype.val,Subtype.val_injective⟩
    have initial (z) : blank.free z = P z := by simp [ListEdgeColoring.free,ListEdgeColoring.used,blank]
    obtain ⟨paint,_,_⟩ := blank.extend_star v N (by simp) enc
      (fun w => initial v ▸ (f w).property)
      (fun w => initial w.val ▸ (mem_filter.mp (ok w)).2)
    have eqGraph : (⊥ : SimpleGraph V) ⊔ starOn v N = touchingCenters G X := by
      rw [bot_sup_eq,singleton]
      ext a d
      change (a ≠ d ∧ ((a = v ∧ d ∈ N) ∨ (d = v ∧ a ∈ N))) ↔
        G.Adj a d ∧ (a ∈ ({v} : Finset V) ∨ d ∈ ({v} : Finset V))
      simp only [mem_singleton,N,mem_neighborFinset]
      constructor
      · rintro ⟨_,⟨rfl,adj⟩ | ⟨rfl,adj⟩⟩
        · exact ⟨adj,.inl rfl⟩
        · exact ⟨adj.symm,.inr rfl⟩
      · rintro ⟨adj,left | right⟩
        · exact ⟨adj.ne,.inl ⟨left,left ▸ adj⟩⟩
        · exact ⟨adj.ne,.inr ⟨right,right ▸ adj.symm⟩⟩
    exact eqGraph ▸ ⟨paint⟩
  · have eq : touchingCenters G X = ⊥ := by
      ext a d
      change G.Adj a d ∧ (a ∈ X ∨ d ∈ X) ↔ False
      simp [not_nonempty_iff_eq_empty.mp ne]
    exact eq ▸ ⟨blank⟩

/-- The first three stages of Lemma 3.3 color the severely restricted center, the edges
whose two centers both have at least two extra exclusions, and all other internal edges. -/
theorem color_internal_centers {G : SimpleGraph V} {P : V → Finset C} {b : V → ℕ} {U : Finset V}
    [Nonempty C] (h : StarPaletteHypotheses G P b U) :
    Nonempty (ListEdgeColoring (touchingCenters G (severeCenters C b) ⊔ insideCenters G U) P) := by
  classical
  let X := severeCenters C b
  let A := heavyCenters U b
  let K := touchingCenters G X
  let H := K ⊔ insideCenters G A
  let F := K ⊔ insideCenters G U
  have high (x : V) (hx : x ∈ X) : x ∈ U := by
    have large : Fintype.card C/2 < b x := (mem_filter.mp hx).2
    exact h.large x (by omega)
  have oneBudget := h.budget
  have heavy : Nonempty (ListEdgeColoring H P) := by
    apply finish_by_single_edges (K := K) (H := H) le_sup_left (color_severe h)
    intro J kj jh p u v edge absent
    have active : (insideCenters G A).Adj u v := edge.resolve_left (fun e => absent (kj e))
    have adj := active.1
    have freeU : u ∉ X := fun mem => absent (kj ⟨adj,.inl mem⟩)
    have freeV : v ∉ X := fun mem => absent (kj ⟨adj,.inr mem⟩)
    let T := univ.filter (fun w => w ≠ u ∧ w ≠ v ∧ 2 ≤ b w)
    have energy := spent_others (b := b) adj.ne T (by simp [T]) (by simp [T])
      (fun w hw => (mem_filter.mp hw).2.2.2)
    have load (s t : V) (miss : ¬J.Adj s t) (ns : s ∉ X) :
        ∀ w, J.Adj s w → w ≠ s ∧ w ≠ t ∧ 2 ≤ b w := by
      intro w sw
      refine ⟨sw.ne.symm,fun eq => miss (eq ▸ sw),?_⟩
      rcases jh sw with old | both
      · have xw : w ∈ X := old.2.resolve_left ns
        have bw : Fintype.card C/2 < b w := (mem_filter.mp xw).2
        have := h.room
        omega
      · exact (mem_filter.mp both.2.2).2
    have du : J.degree u ≤ T.card := card_le_card (fun w hw =>
      mem_filter.mpr ⟨mem_univ _,load u v absent freeU w ((J.mem_neighborFinset u w).mp hw)⟩)
    have dv : J.degree v ≤ T.card := card_le_card (fun w hw => by
      have info := load v u (fun a => absent a.symm) freeV w ((J.mem_neighborFinset v w).mp hw)
      exact mem_filter.mpr ⟨mem_univ _,info.2.1,info.1,info.2.2⟩)
    apply join_free p
    have := h.missing u
    have := h.missing v
    omega
  have hf : H ≤ F := by
    intro u v edge
    rcases edge with old | both
    · exact .inl old
    · exact .inr ⟨both.1,(mem_filter.mp both.2.1).1,(mem_filter.mp both.2.2).1⟩
  apply finish_by_single_edges hf heavy
  intro J hj jf p u v edge absent
  have kj : K ≤ J := (le_sup_left : K ≤ H).trans hj
  have active : (insideCenters G U).Adj u v := edge.resolve_left (fun a => absent (kj a))
  have adj := active.1
  have nu : u ∉ X := fun mem => absent (kj ⟨adj,.inl mem⟩)
  have nv : v ∉ X := fun mem => absent (kj ⟨adj,.inr mem⟩)
  have lower : b u ≤ 1 ∨ b v ≤ 1 := by
    by_contra! h
    exact absent (hj (.inr ⟨adj,mem_filter.mpr ⟨active.2.1,h.1⟩,mem_filter.mpr ⟨active.2.2,h.2⟩⟩))
  have mild (s : V) (ns : s ∉ X) : b s ≤ Fintype.card C/2 :=
    Nat.le_of_not_gt (fun hs => ns (mem_filter.mpr ⟨mem_univ _,hs⟩))
  have degree (s : V) (ns : s ∉ X) : J.degree s ≤ U.card := by
    apply card_le_card
    intro w hw
    rcases jf ((J.mem_neighborFinset s w).mp hw) with old | both
    · exact high w (old.2.resolve_left ns)
    · exact both.2.2
  apply join_free p
  have := h.missing u
  have := h.missing v
  have := h.room
  have := mild u nu
  have := mild v nv
  have := degree u nu
  have := degree v nv
  omega

end Conformability
