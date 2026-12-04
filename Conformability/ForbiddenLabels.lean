import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Conformability

open Finset

private theorem count_slots {V I : Type*} [Fintype V] [DecidableEq I]
    (m : I → ℕ) (p : V ≃ (Σ i, Fin (m i))) (i : I) :
    (univ.filter (fun v => (p v).1 = i)).card = m i := by
  classical
  let g (j : Fin (m i)) := p.symm ⟨i, j⟩
  have inj : Function.Injective g := fun j l h => by
    have eq := p.symm.injective h
    simpa using eq
  have image : univ.filter (fun v => (p v).1 = i) = univ.image g := by
    ext v
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro hi
      cases ht : p v with
      | mk j t =>
        have hji : j = i := by simpa [ht] using hi
        subst j
        exact ⟨t, p.symm_apply_eq.mpr ht.symm⟩
    · rintro ⟨j, rfl⟩
      simp [g]
  rw [image, card_image_of_injective _ inj, card_univ, Fintype.card_fin]

/-- Lemma 3.2. The bounds on each multiplicity, the weighted forbidden
labels of each vertex, the number of vertices forbidding each used label,
and vertex degrees can be taken to be the four manuscript maxima. -/
theorem lemma_3_2 {V I : Type*} [Fintype V] [Fintype I] [DecidableEq I]
    (Q : SimpleGraph V) [DecidableRel Q.Adj] (B : V → Finset I) (m : I → ℕ)
    (k a b D : ℕ) (total : ∑ i, m i = Fintype.card V)
    (classBound : ∀ i, m i ≤ k) (row : ∀ v, ∑ i ∈ B v, m i ≤ a)
    (column : ∀ i, 0 < m i → (univ.filter (fun v => i ∈ B v)).card ≤ b)
    (degree : ∀ v, Q.degree v ≤ D) (room : a + b + 2 * D * k < Fintype.card V) :
    ∃ c : Q.Coloring I, (∀ i, (univ.filter (fun v => c v = i)).card = m i) ∧
      ∀ v, c v ∉ B v := by
  classical
  let Slots := Σ i, Fin (m i)
  let label (p : V ≃ Slots) (v : V) := (p v).1
  let conflicts (p : V ≃ Slots) := univ.filter (fun v =>
    label p v ∈ B v ∨ ∃ u, Q.Adj v u ∧ label p v = label p u)
  have mem_conflicts (p : V ≃ Slots) (v : V) : v ∈ conflicts p ↔
      label p v ∈ B v ∨ ∃ u, Q.Adj v u ∧ label p v = label p u := by simp [conflicts]
  let initial : V ≃ Slots := Fintype.equivOfCardEq (by simp [Slots, Fintype.card_sigma, total])
  let attainable (n : ℕ) := ∃ p : V ≃ Slots, (conflicts p).card = n
  have start : ∃ n, attainable n := ⟨_, initial, rfl⟩
  obtain ⟨p, hp⟩ := Nat.find_spec start
  have minimum (q : V ≃ Slots) : (conflicts p).card ≤ (conflicts q).card :=
    hp ▸ Nat.find_min' start (show attainable (conflicts q).card from ⟨q, rfl⟩)
  let f := label p
  let fiber (i : I) := univ.filter (fun v => f v = i)
  have counts (i : I) : (fiber i).card = m i := count_slots m p i
  have mem_fiber (i : I) (v : V) : v ∈ fiber i ↔ f v = i := by simp [fiber]
  have clean (v : V) : v ∉ conflicts p := by
    intro hv
    let F₁ := (B v).biUnion fiber
    let F₂ := (Q.neighborFinset v).biUnion (fun u => fiber (f u))
    let F₃ := univ.filter (fun w => f v ∈ B w)
    let F₄ := (fiber (f v)).biUnion (fun u => Q.neighborFinset u)
    have h₁ : F₁.card ≤ a := card_biUnion_le.trans (by simpa only [counts] using row v)
    have h₂ : F₂.card ≤ D * k :=
      (card_biUnion_le_card_mul _ _ k (fun u _ => (counts (f u)).le.trans (classBound _))).trans
        (Nat.mul_le_mul_right k (degree v))
    have positive : 0 < m (f v) := (counts _ ▸ card_pos.mpr ⟨v, (mem_fiber _ _).mpr rfl⟩)
    have h₃ : F₃.card ≤ b := column _ positive
    have h₄ : F₄.card ≤ D * k :=
      (card_biUnion_le_card_mul _ _ D (fun u _ => degree u)).trans (by
        rw [counts, Nat.mul_comm]
        exact Nat.mul_le_mul_left D (classBound _))
    have h12 := (card_union_le F₁ F₂).trans (Nat.add_le_add h₁ h₂)
    have h34 := (card_union_le F₃ F₄).trans (Nat.add_le_add h₃ h₄)
    have hset := (card_union_le (F₁ ∪ F₂) (F₃ ∪ F₄)).trans (Nat.add_le_add h12 h34)
    have space : ((F₁ ∪ F₂) ∪ (F₃ ∪ F₄)).card < (univ : Finset V).card := by
      rw [card_univ]
      rw [Nat.mul_assoc] at room
      omega
    obtain ⟨w, _, clear⟩ := exists_mem_notMem_of_card_lt_card space
    simp only [mem_union, not_or] at clear
    have allowV : f w ∉ B v := fun h =>
      clear.1.1 (mem_biUnion.mpr ⟨f w, h, (mem_fiber _ _).mpr rfl⟩)
    have freeV (u : V) (hu : Q.Adj v u) : f w ≠ f u := fun h =>
      clear.1.2 (mem_biUnion.mpr ⟨u, (Q.mem_neighborFinset _ _).mpr hu, (mem_fiber _ _).mpr h⟩)
    have allowW : f v ∉ B w := fun h => clear.2.1 (mem_filter.mpr ⟨mem_univ w, h⟩)
    have freeW (u : V) (hu : Q.Adj w u) : f v ≠ f u := fun h =>
      clear.2.2 (mem_biUnion.mpr ⟨u, (mem_fiber _ _).mpr h.symm,
        (Q.mem_neighborFinset _ _).mpr hu.symm⟩)
    have apart : ¬ Q.Adj v w := fun h => freeW v h.symm rfl
    let q := (Equiv.swap v w).trans p
    have atV : label q v = f w := by simp [q, label, f]
    have atW : label q w = f v := by simp [q, label, f]
    have kept (u : V) (uv : u ≠ v) (uw : u ≠ w) : label q u = f u := by
      simp [q, label, f, Equiv.swap_apply_of_ne_of_ne uv uw]
    have safeV (u : V) (h : Q.Adj v u) : label q v ≠ label q u := by
      rw [atV, kept u h.ne.symm (fun e => apart (e ▸ h))]
      exact freeV u h
    have safeW (u : V) (h : Q.Adj w u) : label q w ≠ label q u := by
      rw [atW, kept u (fun e => apart (e ▸ h.symm)) h.ne.symm]
      exact freeW u h
    have removedV : v ∉ conflicts q := by
      rw [mem_conflicts]
      exact fun h => h.elim (atV ▸ allowV) (fun ⟨u, adj, eq⟩ => safeV u adj eq)
    have removedW : w ∉ conflicts q := by
      rw [mem_conflicts]
      exact fun h => h.elim (atW ▸ allowW) (fun ⟨u, adj, eq⟩ => safeW u adj eq)
    have sub : conflicts q ⊆ conflicts p := by
      intro z hz
      have zv : z ≠ v := fun eq => removedV (eq ▸ hz)
      have zw : z ≠ w := fun eq => removedW (eq ▸ hz)
      rcases (mem_conflicts q z).mp hz with forbidden | ⟨u, adj, eq⟩
      · rw [kept z zv zw] at forbidden
        exact (mem_conflicts p z).mpr (.inl forbidden)
      · have uv : u ≠ v := by
          rintro rfl
          exact safeV z adj.symm eq.symm
        have uw : u ≠ w := by
          rintro rfl
          exact safeW z adj.symm eq.symm
        exact (mem_conflicts p z).mpr (.inr ⟨u, adj, (kept z zv zw).symm.trans (eq.trans (kept u uv uw))⟩)
    exact (Nat.not_lt_of_ge (minimum q)) (card_lt_card ((ssubset_iff_of_subset sub).mpr ⟨v, hv, removedV⟩))
  have proper (u v : V) (h : Q.Adj u v) : f u ≠ f v := fun eq =>
    clean u ((mem_conflicts p u).mpr (.inr ⟨v, h, eq⟩))
  exact ⟨SimpleGraph.Coloring.mk f (fun h => proper _ _ h), counts,
    fun v h => clean v ((mem_conflicts p v).mpr (.inl h))⟩

end Conformability
