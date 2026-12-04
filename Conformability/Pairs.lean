import Conformability.Statements

/-! Matchings in finite graphs and independent vertex pairs. -/

namespace Conformability

open Finset

variable {V : Type*} {G : SimpleGraph V}

/-- The two columns list the distinct ends of the indexed matching edges. -/
def HasMatchingOfSize (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ e : (Fin k × Bool) ↪ V, ∀ i, G.Adj (e (i, false)) (e (i, true))

private theorem insert_pair {k : ℕ} (e : (Fin k × Bool) ↪ V)
    (hmatch : ∀ i, G.Adj (e (i, false)) (e (i, true))) {u v : V} (huv : G.Adj u v)
    (hu : ∀ p, e p ≠ u) (hv : ∀ p, e p ≠ v) : HasMatchingOfSize G (k + 1) := by
  let first : Bool → V := fun b => cond b v u
  let entry : Fin (k + 1) × Bool → V :=
    fun p => Fin.cases first (fun i b => e (i, b)) p.1 p.2
  have hf : Function.Injective first := by
    rintro (_|_) (_|_) h <;> simp_all [first, huv.ne, huv.ne.symm]
  have disj (p : Fin k × Bool) (b : Bool) : e p ≠ first b := by
    cases b
    · exact hu p
    · exact hv p
  have inj : Function.Injective entry := by
    rintro ⟨i, b⟩ ⟨j, c⟩ h
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact Prod.ext rfl (hf h)
      | succ j => exact False.elim (disj (j, c) b h.symm)
    | succ i =>
      cases j using Fin.cases with
      | zero => exact False.elim (disj (i, b) c h)
      | succ j =>
        have he : (i, b) = (j, c) := e.injective h
        cases he
        rfl
  refine ⟨⟨entry, inj⟩, ?_⟩
  intro i
  cases i using Fin.cases with
  | zero => exact huv
  | succ i => exact hmatch i

private theorem rotate_pair {k : ℕ} (e : (Fin k × Bool) ↪ V)
    (hmatch : ∀ i, G.Adj (e (i, false)) (e (i, true))) {u v : V} (hne : u ≠ v)
    (hu : ∀ p, e p ≠ u) (hv : ∀ p, e p ≠ v) (p : Fin k × Bool)
    (h₁ : G.Adj u (e p)) (h₂ : G.Adj v (e (p.1, !p.2))) : HasMatchingOfSize G (k + 1) := by
  classical
  let e' := e.trans (Equiv.swap (e p) v).toEmbedding
  have at_p : e' p = v := Equiv.swap_apply_left _ _
  have elsewhere (t : Fin k × Bool) (h : t ≠ p) : e' t = e t :=
    Equiv.swap_apply_of_ne_of_ne (fun he => h (e.injective he)) (hv t)
  have hadj (i : Fin k) : G.Adj (e' (i, false)) (e' (i, true)) := by
    by_cases h : i = p.1
    · rcases p with ⟨j, b⟩
      change i = j at h
      subst j
      cases b
      · rw [at_p, elsewhere _ (by simp)]
        exact h₂
      · rw [at_p, elsewhere _ (by simp)]
        exact h₂.symm
    · rw [elsewhere _ (fun he => h (congrArg Prod.fst he)),
        elsewhere _ (fun he => h (congrArg Prod.fst he))]
      exact hmatch i
  apply insert_pair e' hadj h₁
  · intro t
    by_cases he : t = p
    · simpa [he, at_p] using hne.symm
    · rw [elsewhere t he]
      exact hu t
  · intro t
    by_cases he : t = p
    · simpa [he, at_p] using (hv p).symm
    · rw [elsewhere t he]
      exact fun he' => he (e.injective he')

private theorem count_neighbors [Fintype V] [DecidableRel G.Adj] {I : Type*} [Fintype I]
    (f : I ↪ V) (u : V) (h : ∀ w, G.Adj u w → ∃ t, f t = w) :
    G.degree u ≤ (univ.filter fun t => G.Adj u (f t)).card := by
  classical
  have sub : G.neighborFinset u ⊆ (univ.filter fun t => G.Adj u (f t)).map f := by
    intro w hw
    have ha := G.mem_neighborFinset u w |>.mp hw
    obtain ⟨t, rfl⟩ := h w ha
    exact mem_map.mpr ⟨t, by simpa using ha, rfl⟩
  simpa using Finset.card_le_card sub

/-- Every prescribed size up to both the minimum degree and half the order is attainable. -/
theorem hasMatchingOfSize_of_degree [Fintype V] [DecidableRel G.Adj] (k : ℕ)
    (hd : ∀ v, k ≤ G.degree v) (hn : 2 * k ≤ Fintype.card V) : HasMatchingOfSize G k := by
  classical
  induction k with
  | zero =>
    exact ⟨⟨fun p => p.1.elim0, fun p => p.1.elim0⟩, fun i => i.elim0⟩
  | succ k ih =>
    obtain ⟨e, he⟩ := ih (fun v => Nat.le_trans (Nat.le_succ k) (hd v)) (by omega)
    let free := (univ.map e)ᶜ
    have hfree : 1 < free.card := by
      simp only [free, card_compl, card_map, card_univ, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_bool]
      omega
    obtain ⟨u, huf, v, hvf, huv⟩ := one_lt_card.mp hfree
    have unused (x) (hx : x ∈ free) (t) : e t ≠ x := by
      intro heq
      exact (mem_compl.mp hx) (mem_map.mpr ⟨t, mem_univ _, heq⟩)
    by_cases hnew : ∃ x ∈ free, ∃ y ∈ free, G.Adj x y
    · obtain ⟨x, hx, y, hy, hxy⟩ := hnew
      exact insert_pair e he hxy (unused x hx) (unused y hy)
    have covered (x) (hx : x ∈ free) (y) (hxy : G.Adj x y) : ∃ t, e t = y := by
      by_contra! h
      apply hnew
      refine ⟨x, hx, y, ?_, hxy⟩
      simpa [free] using h
    let rev : (Fin k × Bool) ↪ (Fin k × Bool) :=
      ⟨fun p => (p.1, !p.2), by rintro ⟨i,b⟩ ⟨j,c⟩ h; simpa using h⟩
    let A := univ.filter fun p => G.Adj u (e p)
    let B := univ.filter fun p => G.Adj v ((rev.trans e) p)
    have hA : G.degree u ≤ A.card := count_neighbors e u (covered u huf)
    have hB : G.degree v ≤ B.card := by
      apply count_neighbors
      intro y hy
      obtain ⟨⟨i,b⟩, rfl⟩ := covered v hvf y hy
      exact ⟨(i,!b), by cases b <;> rfl⟩
    by_cases h : Disjoint A B
    · have hcard := card_le_univ (A ∪ B)
      rw [card_union_of_disjoint h] at hcard
      simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hcard
      have hu := hd u
      have hv := hd v
      omega
    · obtain ⟨p, hp, hp'⟩ := Finset.not_disjoint_iff.mp h
      exact rotate_pair e he huv (unused u huf) (unused v hvf) p
        (mem_filter.mp hp).2 (mem_filter.mp hp').2

/-- Lemma 3.5 of the manuscript. -/
theorem matching_minDegree_half (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    HasMatchingOfSize G (min G.minDegree (Fintype.card V / 2)) := by
  apply hasMatchingOfSize_of_degree
  · intro v
    exact (min_le_left _ _).trans (G.minDegree_le_degree v)
  · have := min_le_right G.minDegree (Fintype.card V / 2)
    omega

private noncomputable def tally {α : Type*} [Fintype α] (p : α → Prop) : ℕ := by
  classical
  exact (univ.filter p).card

private theorem tally_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (p : β → Prop) : tally (fun a => p (e a)) = tally p := by
  classical
  unfold tally
  simp_rw [card_filter]
  exact e.sum_comp (fun b => if p b then (1 : ℕ) else 0)

/-- Number of labels whose vertex class has the given size; unused labels are included. -/
noncomputable def classesOfSize [Fintype V] {k : ℕ} (c : G.Coloring (Fin k)) (r : ℕ) : ℕ :=
  tally fun i => tally (fun v => c v = i) = r

theorem coloringOfIndependentPairs (G : SimpleGraph V) [Fintype V] {k m : ℕ}
    (hm : HasMatchingOfSize Gᶜ m) (hk : Fintype.card V - m ≤ k) :
    ∃ c : G.Coloring (Fin k), classesOfSize c 2 = m ∧
      classesOfSize c 1 = Fintype.card V - 2 * m ∧
      classesOfSize c 0 = k - (Fintype.card V - m) ∧
      ∀ i, (univ.filter (fun v => c v = i)).card ≤ 2 := by
  classical
  obtain ⟨e, he⟩ := hm
  let O := {x : V // x ∉ Set.range e}
  let E := Fin (k - (Fintype.card V - m))
  let slots : ((Fin m × Bool) ⊕ O) ≃ V :=
    ((Equiv.ofInjective e e.injective).sumCongr (Equiv.refl O)).trans
      (Equiv.Set.sumCompl (Set.range e))
  have ho : Fintype.card O + 2 * m = Fintype.card V := by
    have h := Fintype.card_congr slots
    simpa [Fintype.card_prod, Nat.add_comm, Nat.mul_comm] using h
  let L := Fin m ⊕ O ⊕ E
  have hL : Fintype.card L = k := by
    simp only [L, E, Fintype.card_sum, Fintype.card_fin]
    omega
  let label : L ≃ Fin k := Fintype.equivFinOfCardEq hL
  let group : ((Fin m × Bool) ⊕ O) → L
    | .inl p => .inl p.1
    | .inr o => .inr (.inl o)
  let c : G.Coloring (Fin k) := SimpleGraph.Coloring.mk (fun v => label (group (slots.symm v))) (by
    intro x y hxy h
    have h' := label.injective h
    obtain ⟨p, rfl⟩ := slots.surjective x
    obtain ⟨q, rfl⟩ := slots.surjective y
    simp only [Equiv.symm_apply_apply] at h'
    cases p with
    | inl p =>
      cases q with
      | inl q =>
        obtain ⟨i,b⟩ := p
        obtain ⟨j,d⟩ := q
        have hij : i = j := Sum.inl.inj h'
        subst j
        change G.Adj (e (i,b)) (e (i,d)) at hxy
        have hn := (G.compl_adj _ _).mp (he i) |>.2
        cases b <;> cases d <;> first | exact hxy.ne rfl | exact hn hxy | exact hn hxy.symm
      | inr o => simp [group, L] at h'
    | inr p =>
      cases q with
      | inl q => simp [group, L] at h'
      | inr q =>
        have hpq : p = q := Sum.inl.inj (Sum.inr.inj h')
        exact hxy.ne (hpq ▸ rfl))
  let size : L → ℕ
    | .inl _ => 2
    | .inr (.inl _) => 1
    | .inr (.inr _) => 0
  have fiber (l : L) : tally (fun v => c v = label l) = size l := by
    rw [← tally_equiv slots]
    change tally (fun v => label (group (slots.symm (slots v))) = label l) = size l
    simp only [Equiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq]
    rcases l with i | (o | z) <;>
      simp [tally, card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type,
        group, size, L, sum_add_distrib, -sum_boole]
    rw [Finset.sum_ite_eq']
    simp
  have counts (r : ℕ) : classesOfSize c r = tally (fun l => size l = r) := by
    rw [classesOfSize, ← tally_equiv label]
    simp_rw [fiber]
  refine ⟨c, ?_, ?_, ?_, ?_⟩
  · rw [counts]
    simp [tally, card_filter, Fintype.sum_sum_type, size, L, -sum_boole]
  · rw [counts]
    simp [tally, card_filter, Fintype.sum_sum_type, size, L, -sum_boole]
    omega
  · rw [counts]
    simp [tally, card_filter, Fintype.sum_sum_type, size, L, E, -sum_boole]
  · intro j
    obtain ⟨l,rfl⟩ := label.surjective j
    have eq : (univ.filter (fun v => c v = label l)).card = tally (fun v => c v = label l) := by
      unfold tally
      congr 1
      ext
      simp
    rw [eq, fiber]
    rcases l with i | (o | z) <;> simp [size]

/-- Lemma 2.2. The complementary graph supplies the independent pairs. -/
theorem pairSingletonColoring (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    {k : ℕ} (hk : 0 < k) (hdegree : ∀ v, G.degree v < k) (hn : Fintype.card V ≤ 2 * k) :
    ∃ c : G.Coloring (Fin k), classesOfSize c 2 = Fintype.card V - k ∧
      classesOfSize c 1 = Fintype.card V - 2 * (Fintype.card V - k) ∧
      classesOfSize c 0 = k - Fintype.card V ∧
      ∀ i, (univ.filter (fun v => c v = i)).card ≤ 2 := by
  classical
  have hm : HasMatchingOfSize Gᶜ (Fintype.card V - k) := by
    apply hasMatchingOfSize_of_degree
    · intro v
      rw [G.degree_compl]
      have hv := hdegree v
      omega
    · omega
  obtain ⟨c,h₂,h₁,h₀,hs⟩ := coloringOfIndependentPairs G (k := k) hm (by omega)
  exact ⟨c,h₂,h₁,by omega,hs⟩

end Conformability
