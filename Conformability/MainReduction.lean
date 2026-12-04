import Conformability.MainSmall
import Conformability.MainNecessity
import Conformability.SecondAddition
import Conformability.Padding
import Conformability.Maximal
import Mathlib.Logic.Equiv.Fin.Basic

/-! Theorem 1.1 reduced to the three completion theorems and the last
(large deficiency, large cut) regular augmentation in §2.3. -/

open SimpleGraph Finset
open scoped Classical

namespace Conformability

/-- §2.3 Step 3, from the construction of the regular supergraph onward. -/
def DenseCliqueFinish : Prop :=
  ∀ γ β : ℝ, 0 < γ → 0 < β → ∃ N : ℕ, ∀ {n : ℕ}, N ≤ n →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    let D := G.maxDegree
    n + 1 = 2*D → Admissible G D →
    (∀ u v, u ≠ v → G.degree u < D → G.degree v < D → G.Adj u v) →
    8*γ*(D : ℝ)^2 ≤ deficiency G D →
    β^2*(D : ℝ)^2 < edgeCutSize G (deficientSet G D) →
    Nonempty (TotalColoring G (D+1))

private theorem adm_down {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {D : ℕ} (a : Admissible G D) (h : Occurs H G) : Admissible H D := by
  obtain ⟨f, hf⟩ := h
  have tr {X : Type} {J : SimpleGraph X} (copy : Occurs J H) : Occurs J G := by
    obtain ⟨e, he⟩ := copy
    exact ⟨e.trans f, fun {_ _} a => hf (he a)⟩
  exact ⟨fun m J _ c d => a.1 m J (tr c) d, fun ev u v ne c => a.2 ev u v ne (tr c)⟩

/-- Pad by isolated vertices, and then choose a maximal admissible graph on the padded vertex set. -/
private theorem padded_maximal {n m : ℕ} (hn : 0 < n) (hm : n ≤ m)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (adm : Admissible G G.maxDegree)
    (fails : ¬ Nonempty (TotalColoring G (G.maxDegree+1))) :
    ∃ H : SimpleGraph (Fin m), H.maxDegree = G.maxDegree ∧ Admissible H H.maxDegree ∧
      (¬ Nonempty (TotalColoring H (H.maxDegree+1))) ∧
      ∀ x y, x ≠ y → ¬ H.Adj x y → H.degree x < H.maxDegree → H.degree y < H.maxDegree →
        ¬ Admissible (H ⊔ edge x y) H.maxDegree := by
  let e : (Fin n ⊕ Fin (m-n)) ≃ Fin m := finSumFinEquiv.trans (finCongr (by omega))
  let f : Fin n ↪ Fin m := Function.Embedding.inl.trans e.toEmbedding
  let P := G.map f
  let I := withIsolates G (Fin (m-n))
  have hPI : Occurs P I := by
    refine ⟨e.symm.toEmbedding, ?_⟩
    intro x y a
    obtain ⟨u,v,adj,rfl,rfl⟩ := (SimpleGraph.map_adj f G x y).mp a
    change I.Adj (e.symm (e (Sum.inl u))) (e.symm (e (Sum.inl v)))
    simpa [I, withIsolates] using adj
  have bound (z : Fin m) : P.degree z ≤ G.maxDegree := by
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
  have bad : ¬ Nonempty (TotalColoring P (G.maxDegree+1)) := by
    rintro ⟨c⟩
    exact fails (c.of_occurs ⟨f, fun {_ _} h => SimpleGraph.map_adj_apply.mpr h⟩)
  have ap := adm_down (admissible_withIsolates adm (Fin (m-n))) hPI
  obtain ⟨H, sub, aH, cap, failH, maximal⟩ := maximal_counterexample P _ ap
    (fun z => by
      convert! bound z using 1
      exact congrArg (fun inst => @SimpleGraph.degree _ P z inst) (Subsingleton.elim _ _)) bad
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨z, hz⟩ := G.exists_maximal_degree_vertex
  have degree : H.maxDegree = G.maxDegree := by
    apply Nat.le_antisymm (H.maxDegree_le_of_forall_degree_le _ cap)
    rw [hz, ← G.degree_map_apply f z]
    exact (P.degree_le_of_le (v := f z) sub).trans (H.degree_le_maxDegree _)
  exact ⟨H, degree, degree ▸ aH, degree ▸ failH, degree ▸ maximal⟩

/-- The remaining four geometric coloring statements imply the full characterization,
including the endpoint and both parities. -/
theorem characterization_of_completions (two : TwoCores) (one : OneCore) (bip : BipartiteCore)
    (dense : DenseCliqueFinish) : LargeOrderConjecture := by
  obtain ⟨ρ, hρ, N₁, small⟩ := small_core_coloring two one bip
  let γ := ρ/8
  have hγ : 0 < γ := by dsimp [γ]; positivity
  obtain ⟨β, hβ, N₂, sparse⟩ := small_cut_clique_coloring_of_oneCore one hγ
  obtain ⟨N₃, large⟩ := dense γ β hγ hβ
  obtain ⟨K, hK⟩ := exists_nat_ge (2/ρ)
  refine ⟨max 10 (max K (max N₁ (max N₂ N₃))), ?_⟩
  intro n hn G _ density
  constructor
  · exact admissible_of_totalColoring
  intro good
  by_contra fail
  let m := 2*G.maxDegree-1
  have p := le_max_left 10 (max K (max N₁ (max N₂ N₃)))
  have q := (le_max_right 10 (max K (max N₁ (max N₂ N₃)))).trans hn
  have hm : n ≤ m := by dsimp [m]; omega
  obtain ⟨H, hD, adm, bad, maximal⟩ := padded_maximal (by omega) hm G good fail
  let D := H.maxDegree
  have hD' : D = G.maxDegree := hD
  have hD₅ : 5 ≤ D := by omega
  have horder : m+1 = 2*D := by dsimp [m]; omega
  have nk : K ≤ n := (le_max_left _ _).trans q
  have nrest := (le_max_right K _).trans (q.trans hm)
  have Nsmall := (le_max_left N₁ _).trans nrest
  have rest := (le_max_right N₁ _).trans nrest
  have Nsparse := (le_max_left N₂ N₃).trans rest
  have Nlarge := (le_max_right N₂ N₃).trans rest
  have rbound : 1 ≤ ρ*(D : ℝ) := by
    have kn : (K : ℝ) ≤ n := by exact_mod_cast nk
    have nD : (n : ℝ) ≤ 2*D := by exact_mod_cast (show n ≤ 2*D by omega)
    have h := (div_le_iff₀ hρ).mp (hK.trans kn)
    nlinarith only [h, mul_le_mul_of_nonneg_right nD hρ.le]
  have hclique : ∀ u v, u ≠ v → H.degree u < D → H.degree v < D → H.Adj u v := by
    intro u v huv hu hv
    by_contra hnon
    obtain ⟨S, _, _, sz, d⟩ := large_induced_core_of_missing_deficient_edge H hD₅
      (by simpa only [Fintype.card_fin] using horder) H.degree_le_maxDegree adm maximal huv hnon hu hv
    apply bad (small Nsmall H horder adm S sz ?_ (.inr d))
    have h₁ : (deficiency (H.induce (S : Set _)) D : ℝ) ≤ D := by exact_mod_cast d.le
    nlinarith only [h₁, mul_le_mul_of_nonneg_right rbound (Nat.cast_nonneg D)]
  have eqU : deficiency (H.induce (↑(univ : Finset (Fin m)) : Set _)) D = deficiency H D := by
    rw [deficiency_induce_eq_cut_add H _ H.degree_le_maxDegree]
    have hcut : edgeCutSize H univ = 0 := by
      unfold edgeCutSize
      apply sum_eq_zero
      intro z _
      apply card_eq_zero.mpr
      ext w
      simp
    rw [hcut, zero_add]
    rfl
  have mass : 8*γ*(D : ℝ)^2 ≤ deficiency H D := by
    by_contra! h
    apply bad (small Nsmall H horder adm univ (by rw [card_univ, Fintype.card_fin]; omega) ?_
      (.inl ⟨rfl,hclique⟩))
    rw [eqU]
    dsimp [γ] at h
    linarith
  by_cases cut : (edgeCutSize H (deficientSet H D) : ℝ) ≤ β^2*D^2
  · exact bad (sparse Nsparse H horder adm hclique mass cut)
  · exact bad (large Nlarge H horder adm hclique mass (lt_of_not_ge cut))

end Conformability
