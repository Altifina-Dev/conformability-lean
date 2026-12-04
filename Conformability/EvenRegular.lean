import Conformability.Pairs
import Conformability.Walks
import Conformability.RegularExtension
import Conformability.MainNecessity

/-! The even regular case with a fixed positive margin above half the order. -/

namespace Conformability

open SimpleGraph Finset Overfull

/-- Every vertex class of even size can be partitioned into independent pairs. -/
theorem matching_of_even_classes {V I : Type*} [Fintype V] [Fintype I] [DecidableEq I]
    {G : SimpleGraph V} (c : G.Coloring I)
    (even : ∀ i, Even ((univ.filter fun v => c v = i).card)) :
    HasMatchingOfSize Gᶜ (Fintype.card V / 2) := by
  classical
  let F (i : I) := {v : V // c v = i}
  have size (i : I) : Fintype.card (F i) = (univ.filter fun v => c v = i).card := by
    simp [F, Fintype.card_subtype]
  let m (i : I) := Fintype.card (F i) / 2
  let L := Σ i, Fin (m i)
  let pair (i : I) : (Fin (m i) × Bool) ≃ F i := Fintype.equivOfCardEq (by
    obtain ⟨k, hk⟩ := even i
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, m, size, hk]
    omega)
  let pick (p : L × Bool) : V := (pair p.1.1 (p.1.2, p.2)).val
  have inj : Function.Injective pick := by
    rintro ⟨⟨i, u⟩, b⟩ ⟨⟨j, v⟩, d⟩ h
    have ij : i = j := ((pair i (u, b)).property).symm.trans
      ((congrArg (fun x => c x) h).trans (pair j (v, d)).property)
    subst j
    have eq := (pair i).injective (Subtype.ext h)
    cases eq
    rfl
  have surj : Function.Surjective pick := by
    intro v
    obtain ⟨⟨u, b⟩, e⟩ := (pair (c v)).surjective ⟨v, rfl⟩
    exact ⟨(⟨c v, u⟩, b), congrArg Subtype.val e⟩
  have nc := Fintype.card_congr (Equiv.ofBijective pick ⟨inj, surj⟩)
  rw [Fintype.card_prod, Fintype.card_bool] at nc
  let index : Fin (Fintype.card V / 2) ≃ L := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin]; omega)
  let e : (Fin (Fintype.card V / 2) × Bool) ↪ V :=
    (index.prodCongr (Equiv.refl Bool)).toEmbedding.trans ⟨pick, inj⟩
  refine ⟨e, fun i => ?_⟩
  constructor
  · intro eq
    have h := e.injective eq
    simp at h
  · intro adj
    apply c.valid adj
    exact ((pair (index i).1 ((index i).2, false)).property).trans
      ((pair (index i).1 ((index i).2, true)).property).symm

/-- A degree-sized palette at each vertex omits just its assigned vertex color. -/
theorem even_regular_robust (b : ℝ) (hb : 0 < b) :
    ∃ N : ℕ, ∀ {n D : ℕ}, N ≤ n → Even n → n ≤ 2 * (D + 1) →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.IsRegularOfDegree D →
      Conformable G D →
      (∀ u v, b * (n : ℝ) ^ 2 ≤ ((G.finsetWalkLength 3 u v).card : ℝ)) →
      Nonempty (TotalColoring G (D + 1)) := by
  classical
  obtain ⟨η, hη, m₀, _, ordinary, _⟩ := theorem_3_1 b hb 3 (by decide) (by decide)
  obtain ⟨k, hk⟩ := exists_nat_ge (2 / η)
  refine ⟨max m₀ k, ?_⟩
  intro n D hn hnEven hnD G _ reg conf hw
  have room : (2 : ℝ) ≤ η * n := by
    rw [mul_comm, ← div_le_iff₀ hη]
    exact hk.trans (by exact_mod_cast (le_max_right m₀ k).trans hn)
  obtain ⟨c, h⟩ := conf
  have fzero : deficiency G D = 0 := by simp [deficiency, reg.degree_eq]
  have even (i : Fin (D+1)) : Even ((univ.filter fun v => c v = i).card) := by
    rw [fzero, Nat.le_zero, oppositeParityCount, Finset.card_eq_zero] at h
    have empty := Finset.eq_empty_iff_forall_notMem.mp h i
    simp only [mem_filter, mem_univ, true_and, not_not, Fintype.card_fin] at empty
    change Even (colorClassSize (fun v => c v) i)
    exact Nat.even_iff.mpr (empty.trans (Nat.even_iff.mp hnEven))
  have hm := matching_of_even_classes c even
  obtain ⟨l, _, h₁, _, small⟩ := coloringOfIndependentPairs G (k := D+1) hm (by
    rw [Fintype.card_fin]; obtain ⟨t, ht⟩ := hnEven; omega)
  have no_one : classesOfSize l 1 = 0 := by
    rw [h₁, Fintype.card_fin]; obtain ⟨t, ht⟩ := hnEven; omega
  let P (v : Fin n) : Finset (Fin (D+1)) := univ.erase (l v)
  have count (i : Fin (D+1)) : CoreShape.requests P univ i =
      n - (univ.filter fun v => l v = i).card := by
    have eq : (univ.filter fun v => i ∈ P v) = (univ.filter fun v => l v = i)ᶜ := by
      ext v; simp [P, ne_comm]
    unfold CoreShape.requests
    rw [eq, card_compl, Fintype.card_fin]
  obtain ⟨z, hz⟩ := ordinary n (D+1) G P (by omega) ((le_max_left m₀ k).trans hn)
    (fun v => by simp [P, reg.degree_eq]) (fun v => by simp [P]; linarith)
    (fun i => by
      rw [count]
      have s := small i
      have no : (univ.filter fun v => l v = i).card ≠ 1 := by
        intro he
        let fiber (j : Fin (D+1)) :=
          (@Finset.filter (Fin n) (fun v => l v = j) (Classical.decPred _) univ).card
        have hi : fiber i = 1 := by
          convert! he using 2
          ext v
          simp
        have hpos : 0 < classesOfSize l 1 := by
          change 0 < (@Finset.filter _ (fun j => fiber j = 1) (Classical.decPred _) univ).card
          exact Finset.card_pos.mpr ⟨i, by simpa only [mem_filter, mem_univ, true_and] using hi⟩
        omega
      have hcard := Finset.card_le_univ (univ.filter fun v => l v = i)
      rw [Fintype.card_fin] at hcard
      obtain ⟨t, ht⟩ := hnEven
      constructor
      · exact Nat.even_iff.mpr (by omega)
      · have : n - (n - (univ.filter fun v => l v = i).card) ≤ 2 := by omega
        exact (by exact_mod_cast this : ((n - (n - (univ.filter fun v => l v = i).card) : ℕ) : ℝ) ≤ 2).trans room)
    hw
  exact totalColoring_of_palette_extension (SimpleGraph.Copy.id G) l _ z hz
    (fun v => by simp [P])

/-- In the even regular case a fixed degree margin above half the order supplies the walks. -/
theorem even_regular_above_half (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ {n : ℕ}, N ≤ n → Even n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.IsRegularOfDegree G.maxDegree → (1 / 2 + ε) * n ≤ (G.maxDegree : ℝ) →
      (Nonempty (TotalColoring G (G.maxDegree + 1)) ↔ Admissible G G.maxDegree) := by
  obtain ⟨N, apply_core⟩ := even_regular_robust ε hε
  refine ⟨max N 1, ?_⟩
  intro n hn hEven G _ reg dense
  constructor
  · exact admissible_of_totalColoring
  · intro adm
    have pos : 0 < n := (le_max_right N 1).trans hn
    have : NeZero n := ⟨Nat.ne_of_gt pos⟩
    have hmargin : 0 ≤ ε * n := by positivity
    have half : (n : ℝ) / 2 ≤ G.maxDegree := by linarith
    have h2 : n ≤ 2 * G.maxDegree := by
      exact_mod_cast (show (n : ℝ) ≤ 2 * G.maxDegree by linarith)
    have conform := adm.1 n G ⟨Function.Embedding.refl _, fun {_ _} h => h⟩ rfl
    apply apply_core ((le_max_left N 1).trans hn) hEven (by omega) G reg conform
    intro u v
    have deg := three_walks_lower_bound G u v
    rw [reg.minDegree_eq, Fintype.card_fin] at deg
    have degR : (G.maxDegree : ℝ) * (2 * G.maxDegree - n) ≤
        ((G.finsetWalkLength 3 u v).card : ℝ) := by
      simpa only [Nat.cast_mul, Nat.cast_sub h2, Nat.cast_ofNat] using
        (Nat.cast_le.mpr deg : ((G.maxDegree * (2 * G.maxDegree - n) : ℕ) : ℝ) ≤ _)
    have factor : 2 * (ε * n) ≤ 2 * (G.maxDegree : ℝ) - n := by linarith
    have product := mul_le_mul half factor (by positivity) (by positivity)
    exact (by nlinarith only [product] : ε * (n : ℝ)^2 ≤ G.maxDegree * (2 * (G.maxDegree : ℝ) - n)).trans degR

end Conformability
