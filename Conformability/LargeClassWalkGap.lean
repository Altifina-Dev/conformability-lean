import Conformability.IndependentWalkCount
import Conformability.Exchange
import Mathlib.Algebra.Order.Archimedean.Real.Basic

namespace Conformability
open SimpleGraph Finset
open scoped Classical
open private augmented_size from Conformability.Exchange
open private induced_walk_count_le from Conformability.Walks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}

/-- The sum of the degrees outside an independent set consists of its
internal directed incidences and all incidences coming from the set. -/
theorem outside_dart_degree_account (I : Finset V) (ind : ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) :
    (outsideDarts G I).card + (∑ x ∈ I, G.degree x) = ∑ x ∈ Iᶜ, G.degree x := by
  classical
  let f (x y : V) := if G.Adj x y then 1 else 0
  have symmetry (x y : V) : f x y = f y x := by
    by_cases h : G.Adj x y
    · simp [f,h,h.symm]
    · simp [f,h,show ¬ G.Adj y x from fun e => h e.symm]
  have deg (x : V) : G.degree x = ∑ y, f x y := by
    change _ = ∑ y, if G.Adj x y then 1 else 0
    rw [← card_filter,← G.card_neighborFinset_eq_degree x]
    congr 1
    ext y
    simp [G.mem_neighborFinset]
  have split (x : V) : (∑ y ∈ I, f x y) + (∑ y ∈ Iᶜ, f x y) = G.degree x := by
    rw [deg,sum_add_sum_compl]
  have gI (x : V) (hx : x ∈ I) : G.degree x = ∑ y ∈ Iᶜ, f x y := by
    have zero : ∑ y ∈ I, f x y = 0 := sum_eq_zero fun y hy => by simp [f,ind x hx y hy]
    simpa [zero] using (split x).symm
  have gc : (∑ x ∈ I, G.degree x) = ∑ y ∈ Iᶜ, ∑ x ∈ I, f y x := by
    rw [sum_congr rfl gI,sum_comm]
    exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => symmetry x y
  have darts : (outsideDarts G I).card = ∑ x ∈ Iᶜ, ∑ y ∈ Iᶜ, f x y := by
    unfold outsideDarts
    rw [card_filter,sum_product]
  rw [darts,gc,← sum_add_distrib]
  exact sum_congr rfl fun x _ => (add_comm _ _).trans (split x)

/-- A legal augmented independent class with k = D−|W| leaves at most
(2k+3)n directed incidences outside its underlying vertex class. -/
theorem outside_darts_le_degree_gap (c : G.Coloring (Fin (D+1)))
    {O : V → Finset (Fin (D+1))} (hO : LegalOmissions c O) (i : Fin (D+1))
    (degree : ∀ v, G.degree v ≤ D) (order : Fintype.card V+1 ≤ 2*D)
    (room : D+1+deficiency G D ≤ Fintype.card V) :
    (outsideDarts G (univ.filter (fun v => c v=i))).card ≤
      (2*(D-(augmentedClass c O i).card)+3)*Fintype.card V := by
  classical
  let I := univ.filter (fun v => c v=i)
  let W := augmentedClass c O i
  let n := Fintype.card V
  let k := D-W.card
  have ind (u : V) (hu : u ∈ I) (v : V) (hv : v ∈ I) : ¬ G.Adj u v :=
    fun h => c.valid h ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm)
  have size := outside_dart_degree_account I ind
  have dI : (∑ v ∈ I, G.degree v) + (∑ v ∈ I, (D-G.degree v)) = I.card*D := by
    rw [← sum_add_distrib]
    exact sum_const_nat (s := I)
      (f := fun v => G.degree v + (D-G.degree v)) (m := D) (fun v _ => by have := degree v;omega)
  have defI : (∑ v ∈ I, (D-G.degree v)) ≤ deficiency G D :=
    sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have dc : (∑ x ∈ Iᶜ, G.degree x) ≤ Iᶜ.card*D := by
    simpa using sum_le_sum (s := Iᶜ) (fun x _ => degree x)
  have cols : Iᶜ.card+I.card = n := by simp [n,card_compl,card_le_univ]
  have wsize : W.card ≤ I.card+1 := by
    have h : W.card = I.card + evenClassIndicator I.card := augmented_size c hO i
    unfold evenClassIndicator at h
    omega
  have kd : D ≤ k+W.card := by dsimp [k];omega
  have count : Iᶜ.card ≤ I.card+2*(k+1) := by change n+1 ≤ 2*D at order;omega
  have big := Nat.mul_le_mul_right D count
  change D+1+deficiency G D ≤ n at room
  have cap := Nat.mul_le_mul_left (2*(k+1)) (show D ≤ n by omega)
  change (outsideDarts G I).card ≤ (2*k+3)*n
  nlinarith

/-- An odd walk lower bound between the vertices of T forces the
Theorem 3.8 degree gap for a large augmented class. A single vertex of
the underlying class in T suffices because the walk hypothesis includes
equal endpoints. -/
theorem large_class_degree_gap (b β : ℝ) (hb : 0 < b) (hβ : 0 < β) (ℓ : ℕ)
    (odd : Odd ℓ) (hlen : 3 ≤ ℓ) :
    ∃ n₀ : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
      {D : ℕ} (c : G.Coloring (Fin (D+1))) {O : V → Finset (Fin (D+1))},
      LegalOmissions c O → ∀ i : Fin (D+1), n₀ ≤ Fintype.card V →
      β*Fintype.card V ≤ ((augmentedClass c O i).card : ℝ) →
      (∀ v, G.degree v ≤ D) → Fintype.card V+1 ≤ 2*D →
      D+1+deficiency G D ≤ Fintype.card V →
      ∀ T : Finset V, ((Tᶜ).card : ℝ) ≤ β/4*Fintype.card V →
      (∀ x y : T, b*(Fintype.card V : ℝ)^(ℓ-1) ≤
        (((G.induce (T : Set V)).finsetWalkLength ℓ x y).card : ℝ)) →
      (b/(8*ℓ)) * Fintype.card V ≤ ((D-(augmentedClass c O i).card : ℕ):ℝ) := by
  obtain ⟨N,hn⟩ := exists_nat_gt (max (8/β) (8*(ℓ:ℝ)/b))
  refine ⟨N,?_⟩
  intro V _ _ G _ D c O hO i nN large degree order room T dense walks
  classical
  let I := univ.filter (fun v => c v=i)
  let W := augmentedClass c O i
  let n := Fintype.card V
  let k := D-W.card
  let r := ℓ-3
  have len : ℓ=r+3 := by dsimp [r];omega
  have threshold : max (8/β) (8*(ℓ:ℝ)/b) < (n:ℝ) := hn.trans_le (by exact_mod_cast nN)
  have nb : (8:ℝ) < β*n := by
    have h := (div_lt_iff₀ hβ).mp ((le_max_left ..).trans_lt threshold)
    linarith
  have nℓ : 8*(ℓ:ℝ) < b*n := by
    have h := (div_lt_iff₀ hb).mp ((le_max_right ..).trans_lt threshold)
    linarith
  have np : 0 < (n:ℝ) := by by_contra! h;nlinarith [mul_nonpos_of_nonneg_of_nonpos hβ.le h]
  have wis : W.card ≤ I.card+1 := by
    have h : W.card = I.card+evenClassIndicator I.card := augmented_size c hO i
    unfold evenClassIndicator at h
    omega
  have wis' : (W.card:ℝ) ≤ (I.card:ℝ)+1 := by exact_mod_cast wis
  have meet : ∃ v ∈ I, v ∈ T := by
    by_contra! miss
    have sub : I ⊆ Tᶜ := fun v hv => mem_compl.mpr (miss v hv)
    have rr : (I.card:ℝ) ≤ (Tᶜ.card:ℝ) := by exact_mod_cast card_le_card sub
    change β*n ≤ (W.card:ℝ) at large
    change (Tᶜ.card:ℝ) ≤ β/4*n at dense
    linarith
  obtain ⟨u,ui,ut⟩ := meet
  let x : T := ⟨u,ut⟩
  have lift := induced_walk_count_le G T ℓ x x
  have wu := (walks x x).trans (by exact_mod_cast lift : _ ≤ ((G.finsetWalkLength ℓ u u).card:ℝ))
  have ind (a : V) (ha : a ∈ I) (z : V) (hz : z ∈ I) : ¬ G.Adj a z :=
    fun edge => c.valid edge ((mem_filter.mp ha).2.trans (mem_filter.mp hz).2.symm)
  have wc := odd_walk_count_through_outside_edges G I ind ui ui r (len ▸ odd)
  have e := outside_darts_le_degree_gap c hO i degree order room
  change (outsideDarts G I).card ≤ (2*k+3)*n at e
  have upper : (G.finsetWalkLength ℓ u u).card ≤ ℓ * ((2*k+3)*n) * n^r := by
    rw [len]
    exact wc.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) e))
  have num : b*(n:ℝ)^(ℓ-1) ≤ (ℓ:ℝ)*((2*(k:ℝ)+3)*n)*(n:ℝ)^r := wu.trans (by exact_mod_cast upper)
  have p := pow_pos np r
  have ex : ℓ-1 = r+2 := by omega
  rw [ex,pow_add] at num
  have reduced : b*n ≤ (ℓ:ℝ)*(2*k+3) := by
    apply (mul_le_mul_iff_left₀ (mul_pos np p)).mp
    nlinarith [num]
  have ℓpos : 0 < (ℓ:ℝ) := by exact_mod_cast (show 0 < ℓ by omega)
  change b/(8*ℓ)*n ≤ (k:ℝ)
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  nlinarith
end Conformability
