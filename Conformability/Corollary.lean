import Conformability.SmallDeficiency
import Conformability.ChenFu
import Mathlib.Combinatorics.SimpleGraph.Operations

/-! The deduction of Corollary 1.2 from Theorem 1.1. -/

namespace Conformability

open SimpleGraph Finset
open scoped Classical

private theorem admissible_of_two_full {n : ℕ} (K : SimpleGraph (Fin n)) [DecidableRel K.Adj]
    {d : ℕ} (hd : 3 ≤ d) (hn : n ≤ 2*d-1) (u v : Fin n)
    (hfull : ∀ z, d ≤ K.degree z → z = u ∨ z = v) : Admissible K d := by
  constructor
  · intro m J _ hcopy hmax
    by_contra hb
    obtain ⟨f, hf⟩ := hcopy
    let F : J.Copy K := ⟨⟨f, fun h => hf h⟩, f.injective⟩
    have hcard : m ≤ n := by simpa using Fintype.card_le_of_injective f f.injective
    have bound := small_deficiency_of_not_conformable J hmax hd
      (by simpa using hcard.trans hn) hb
    have : Nonempty (Fin m) := by
      cases m with
      | zero => simp at hmax; omega
      | succ m => infer_instance
    have hm := J.maxDegree_lt_card_verts
    rw [Fintype.card_fin, hmax] at hm
    let S := univ.filter (fun z => f z = u ∨ f z = v)
    have hS : S.card ≤ 2 := by
      have hh : S.card ≤ ({u,v} : Finset (Fin n)).card := by
        apply card_le_card_of_injOn f
        · intro z hz
          simpa using (mem_filter.mp hz).2
        · exact f.injective.injOn
      exact hh.trans card_le_two
    have hdef : Sᶜ.card ≤ deficiency J d := by
      calc
        _ = ∑ _ ∈ Sᶜ, 1 := by simp
        _ ≤ ∑ z ∈ Sᶜ, (d - J.degree z) := by
          apply sum_le_sum
          intro z hz
          have hsmall : J.degree z < d := by
            by_contra! h
            apply (mem_compl.mp hz)
            apply mem_filter.mpr
            exact ⟨mem_univ _, hfull _ (h.trans (F.degree_le z))⟩
          omega
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
    rw [card_compl, Fintype.card_fin] at hdef
    omega
  · intro _ a b hab copy
    obtain ⟨f,hf⟩ := copy
    let F : (subdividedClique a b).Copy K := ⟨⟨f, fun h => hf h⟩, f.injective⟩
    have pair (x : Fin (d+1)) : f (some x) = u ∨ f (some x) = v := by
      apply hfull
      have h := F.degree_le (some x)
      rwa [subdividedClique_degree hab x] at h
    have hcard : (univ : Finset (Fin (d+1))).card ≤ ({u,v} : Finset (Fin n)).card := by
      apply card_le_card_of_injOn (fun x => f (some x))
      · intro x _
        simpa using pair x
      · exact (f.injective.comp (Option.some_injective _)).injOn
    have := hcard.trans card_le_two
    simp at this
    omega

private theorem degree_add_missing {V : Type*} [Fintype V] [DecidableEq V]
    (P : SimpleGraph V) [DecidableRel P.Adj]
    {u v : V} (hne : u ≠ v) (hna : ¬ P.Adj u v) (z : V) :
    (P ⊔ edge u v).degree z = P.degree z + (if z = u ∨ z = v then 1 else 0) := by
  by_cases hu : z = u
  · subst z
    have N : (P ⊔ edge u v).neighborFinset u = insert v (P.neighborFinset u) := by
      ext w
      simp only [mem_neighborFinset, mem_insert, sup_adj, edge_adj]
      grind
    rw [← card_neighborFinset_eq_degree, N, card_insert_of_notMem (by simpa using hna),
      card_neighborFinset_eq_degree]
    simp
  by_cases hv : z = v
  · subst z
    have N : (P ⊔ edge u v).neighborFinset v = insert u (P.neighborFinset v) := by
      ext w
      simp only [mem_neighborFinset, mem_insert, sup_adj, edge_adj]
      grind
    rw [← card_neighborFinset_eq_degree, N,
      card_insert_of_notMem (by simpa using (fun h => hna h.symm : ¬ P.Adj v u)),
      card_neighborFinset_eq_degree]
    simp
  have N : (P ⊔ edge u v).neighborFinset z = P.neighborFinset z := by
    ext w
    simp [edge_adj, hu, hv]
  have hcard := congrArg Finset.card N
  simp only [card_neighborFinset_eq_degree] at hcard
  simpa [hu, hv] using hcard

/-- Corollary 1.2, keeping the threshold from Theorem 1.1 when it is at least four. -/
theorem totalBoundAt_of_mainAt {n₀ : ℕ} (h₀ : 4 ≤ n₀) (main : MainAt n₀) :
    TotalBoundAt n₀ := by
  intro n hn G _ horder
  classical
  let D := G.maxDegree
  let N := 2*D+1
  have hnN : n ≤ N := horder
  have hD : 2 ≤ D := by change n ≤ 2*D+1 at horder; omega
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let f : Fin n ↪ Fin N := Fin.castLEEmb hnN
  let P := G.map f
  obtain ⟨a, ha⟩ := G.exists_maximal_degree_vertex
  let u := f a
  have hdu : P.degree u = D := (G.degree_map_apply f a).trans ha.symm
  have bound (z : Fin N) : P.degree z ≤ D := by
    by_cases hz : ∃ t, f t = z
    · obtain ⟨t,rfl⟩ := hz
      exact (G.degree_map_apply f t).le.trans (G.degree_le_maxDegree t)
    · have hN : P.neighborFinset z = ∅ := by
        ext w
        simp only [mem_neighborFinset, notMem_empty, iff_false]
        intro h
        obtain ⟨t, _, _, he, _⟩ := (SimpleGraph.map_adj f G z w).mp h
        exact hz ⟨t, he⟩
      rw [← P.card_neighborFinset_eq_degree, hN, card_empty]
      exact Nat.zero_le _
  have hc : 0 < Pᶜ.degree u := by
    rw [P.degree_compl, Fintype.card_fin, hdu]
    dsimp [N]
    omega
  obtain ⟨v,hv⟩ := (Pᶜ.degree_pos_iff_exists_adj u).mp hc
  obtain ⟨hne,hna⟩ := (P.compl_adj u v).mp hv
  let K := P ⊔ edge u v
  have kd (z : Fin N) : K.degree z = P.degree z + (if z = u ∨ z = v then 1 else 0) :=
    degree_add_missing P hne hna z
  have hmax : K.maxDegree = D+1 := by
    apply Nat.le_antisymm
    · apply K.maxDegree_le_of_forall_degree_le
      intro z
      have hz := bound z
      rw [kd]
      split_ifs <;> omega
    · have h := K.degree_le_maxDegree u
      simpa [kd, hdu] using h
  have good : Admissible K (D+1) := by
    apply admissible_of_two_full K (d := D+1) (by omega) (by dsimp [N]; omega) u v
    intro z hz
    by_contra h
    have hh := bound z
    rw [kd] at hz
    simp [h] at hz
    omega
  have mainK := main N (hn.trans hnN) K
    (by rw [hmax]; dsimp [N]; omega)
  rw [hmax] at mainK
  obtain ⟨T⟩ := mainK.mpr good
  apply T.of_occurs
  refine ⟨f, ?_⟩
  intro x y h
  exact (le_sup_left : P ≤ K) (SimpleGraph.map_adj_apply.mpr h)

/-- The two conclusions hold at a common threshold whenever the main characterization holds. -/
theorem characterization_and_total_bound (hmain : LargeOrderConjecture) :
    ∃ n₀, MainAt n₀ ∧ TotalBoundAt n₀ := by
  obtain ⟨k, hk⟩ := hmain
  have h : MainAt (max k 4) := fun n hn => hk n ((le_max_left k 4).trans hn)
  exact ⟨max k 4, h, totalBoundAt_of_mainAt (le_max_right k 4) h⟩

end Conformability
