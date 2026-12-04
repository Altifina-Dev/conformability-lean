import Conformability.SingleLargeShoreReduction
import Conformability.OppositeShoreSingletons

namespace Conformability
open SimpleGraph Finset
open scoped Classical
open private cls sz from Conformability.SeparatorSwap
open private augmented_size from Conformability.Exchange

private theorem shore_card_upper {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (D h : ℕ) (A B : Finset V) (anti : ∀ a ∈ A, ∀ b ∈ B, ¬G.Adj a b)
    (nB : Fintype.card V ≤ h*B.card) (pos : 0 < Fintype.card V)
    (order : Fintype.card V+1 ≤ 2*D) (room : D+1+deficiency G D ≤ Fintype.card V) :
    A.card ≤ D+h := by
  classical
  have Bpos : 0 < B.card := by by_contra! h';rw [show B.card=0 by omega,mul_zero] at nB;omega
  have low : ∃ v ∈ B, D-G.degree v ≤ h := by
    by_contra! bad
    have mass : B.card*(h+1) ≤ ∑ v ∈ B, (D-G.degree v) := by
      simpa using sum_le_sum (s := B) (fun v hv => (show h+1 ≤ D-G.degree v from bad v hv))
    have cap : (∑ v ∈ B, (D-G.degree v)) ≤ deficiency G D :=
      sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    nlinarith
  obtain ⟨v,hv,loss⟩ := low
  have dis : Disjoint A (G.neighborFinset v) := Finset.disjoint_left.mpr
    (fun w wa wn => anti w wa v hv ((G.mem_neighborFinset _ _).mp wn).symm)
  have size := card_le_univ (A ∪ G.neighborFinset v)
  rw [card_union_of_disjoint dis,card_neighborFinset_eq_degree] at size
  omega

/-- A failed matching for the first large class permits an extremal coloring with
two free singleton vertices on opposite anticomplete shores. The recoloring fixes
the large class and every separator vertex. -/
theorem failed_first_matching_opposite_singletons (b β : ℝ) (hb : 0 < b) (hβ : 0 < β)
    (ℓ : ℕ) (len : 3 ≤ ℓ) (oddℓ : Odd ℓ) :
    ∃ s₀ n₀ : ℕ, ∀ {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
      {D : ℕ} {Y : Finset V} (c : G.Coloring (Fin (D+1))),
      ExtremalSaturated Y c → ∀ {O : V → Finset (Fin (D+1))}, LegalOmissions c O →
      ∀ i, n₀ ≤ Fintype.card V → β*Fintype.card V ≤ ((augmentedClass c O i).card : ℝ) →
      Odd (Fintype.card V) → (∀ v, G.degree v ≤ D) → Fintype.card V+1 ≤ 2*D →
      D+1+deficiency G D ≤ Fintype.card V →
      (∀ y ∈ Y, G.degree y < D) → (2 ≤ Y.card ∨ ∀ y, G.degree y < D → y ∈ Y) →
      ∀ T : Finset V, (Tᶜ.card : ℝ) ≤ β/4*Fintype.card V →
      (∀ x y : T, b*(Fintype.card V : ℝ)^(ℓ-1) ≤ (((G.induce (T : Set V)).finsetWalkLength ℓ x y).card : ℝ)) →
      (∀ M : (requestGraph G (augmentedClass c O i) ∅).Subgraph, ¬M.IsPerfectMatching) →
      ∃ (S A B F : Finset V) (c' : G.Coloring (Fin (D+1))),
        S.card ≤ s₀ ∧ Disjoint S (cls c' i) ∧ Disjoint A B ∧ A ∪ B = (cls c' i ∪ S)ᶜ ∧
        (∀ x ∈ A, ∀ y ∈ B, ¬G.Adj x y) ∧ ExtremalSaturated Y c' ∧
        (∀ l, sz c' l = sz c l) ∧ cls c' i = cls c i ∧ (∀ v ∈ F ∪ S, c' v = c v) ∧
        F ⊆ Y ∧ F.card ≤ 2 ∧ (∀ l, sz c' l % 2 = 0 → ∃ y ∈ F, c' y ≠ l) ∧
        ∃ x ∈ A, ∃ z ∈ B, sz c' (c' x) = 1 ∧ sz c' (c' z)=1 ∧
          ∀ v ∈ F ∪ S, c' v ≠ c' x ∧ c' v ≠ c' z := by
  classical
  obtain ⟨s₀,n₀,shore⟩ := failed_first_matching_two_shores b β hb hβ ℓ len oddℓ
  let a := b/(16*ℓ)
  have lp : 0 < (ℓ:ℝ) := by exact_mod_cast (show 0<ℓ by omega)
  have ap : 0 < a := by dsimp [a];positivity
  obtain ⟨h,hh⟩ := exists_nat_ge (1/a)
  let g := h+s₀+2
  let lim := h*(3*g+2)+3*g+s₀+12
  obtain ⟨N,hN⟩ := exists_nat_gt (((lim:ℕ):ℝ)/β)
  refine ⟨s₀,max n₀ N,?_⟩
  intro V _ G _ D Y c hc O hO i hn density odd cap order room ydef ys T tsize walks fails
  let n := Fintype.card V
  have thr := hN.trans_le (show (N:ℝ) ≤ n by exact_mod_cast (le_max_right n₀ N).trans hn)
  have num : (lim:ℝ) < ((augmentedClass c O i).card:ℝ) :=
    ((div_lt_iff₀ hβ).mp thr).trans_le (by simpa [mul_comm] using density)
  have int : lim < (augmentedClass c O i).card := by exact_mod_cast num
  have aug := augmented_size c hO i
  change _ = sz c i+evenClassIndicator (sz c i) at aug
  unfold evenClassIndicator at aug
  have full : lim ≤ sz c i := by omega
  obtain ⟨S,A,B,sSize,srcDis,dis,cover,wa,wb,anti⟩ := shore c hc hO i ((le_max_left ..).trans hn)
    density odd cap order room ydef ys T tsize walks fails
  have linear (m : ℕ) (wm : a*n ≤ (m:ℝ)) : n ≤ h*m := by
    have ah := (div_le_iff₀ ap).mp hh
    have hr : 0 ≤ (h:ℝ) := by positivity
    have nr : 0 ≤ (n:ℝ) := by positivity
    have z := mul_le_mul_of_nonneg_left wm hr
    have t := mul_le_mul_of_nonneg_right ah nr
    exact_mod_cast (show (n:ℝ) ≤ (h:ℝ)*m by nlinarith)
  have ma := linear A.card wa
  have mb := linear B.card wb
  have pos : 0 < n := by omega
  have aSize : A.card ≤ D+g := (shore_card_upper D h A B anti mb pos order room).trans (by dsimp [g];omega)
  have bSize : B.card ≤ D+g := (shore_card_upper D h B A (fun v hv w hw e => anti w hw v hv e.symm)
    ma pos order room).trans (by dsimp [g];omega)
  obtain ⟨F,sub,few,support⟩ := exists_two_support_witnesses c hc.1
  dsimp [lim] at full
  obtain ⟨c',ext,sizes,source,fix,singles⟩ := opposite_shore_free_singletons c hc sub few support i A B S
    dis cover anti h g (by omega) (by dsimp [g];omega) (by omega) aSize bSize ma mb
    (by omega) cap order room
  refine ⟨S,A,B,F,c',sSize,source ▸ srcDis,dis,source ▸ cover,anti,ext,sizes,source,fix,sub,few,?_,singles⟩
  intro l even
  obtain ⟨y,hy,yl⟩ := support l (by rwa [←sizes l])
  exact ⟨y,hy,by rwa [fix y (mem_union_left _ hy)]⟩

end Conformability
