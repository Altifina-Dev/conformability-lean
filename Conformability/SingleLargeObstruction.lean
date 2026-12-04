import Conformability.SingleLargeOpposite
import Conformability.TerminalDeficiency

namespace Conformability
open SimpleGraph Finset
open scoped Classical
open private cls sz from Conformability.SeparatorSwap
open private augmented_size from Conformability.Exchange

/-- Under the full walk and extremality hypotheses, failed matching in the
first large color forces bounded total deficiency. The original source class
is odd, and every component of its bounded Tutte separator has order strictly
greater than the residual degree bound. -/
theorem failed_first_matching_large_components (b β : ℝ) (hb : 0 < b) (hβ : 0 < β)
    (ℓ : ℕ) (len : 3 ≤ ℓ) (oddℓ : Odd ℓ) :
    ∃ B₀ n₀ : ℕ, ∀ {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
      {D : ℕ} {Y : Finset V} (c : G.Coloring (Fin (D+1))),
      ExtremalSaturated Y c → ∀ {O : V → Finset (Fin (D+1))}, LegalOmissions c O →
      ∀ i, n₀ ≤ Fintype.card V → β*Fintype.card V ≤ ((augmentedClass c O i).card : ℝ) →
      Odd (Fintype.card V) → (∀ v, G.degree v ≤ D) → Fintype.card V+1 ≤ 2*D →
      D+1+deficiency G D ≤ Fintype.card V →
      (∀ y ∈ Y, G.degree y < D) → (2 ≤ Y.card ∨ ∀ y, G.degree y < D → y ∈ Y) →
      ∀ T : Finset V, (Tᶜ.card : ℝ) ≤ β/4*Fintype.card V →
      (∀ x y : T, b*(Fintype.card V : ℝ)^(ℓ-1) ≤ (((G.induce (T : Set V)).finsetWalkLength ℓ x y).card : ℝ)) →
      (∀ M : (requestGraph G (augmentedClass c O i) ∅).Subgraph, ¬M.IsPerfectMatching) →
      sz c i % 2 = 1 ∧ augmentedClass c O i = cls c i ∧ deficiency G D ≤ B₀ ∧
      ∃ X : Set {v : V // v ∉ augmentedClass c O i}, X.ncard ≤ B₀ ∧
        X.ncard+2 ≤ ((⊤ : (requestGraph G (augmentedClass c O i) ∅).Subgraph).deleteVerts X).coe.oddComponents.ncard ∧
        let Z := augmentedClass c O i ∪ separatorVertices (augmentedClass c O i) X
        ∀ C : (requestGraph G Z ∅).ConnectedComponent,
          D-Z.card < (residualComponentVertices Z ∅ C).card := by
  classical
  obtain ⟨s₀,n₀,opposite⟩ := failed_first_matching_opposite_singletons b β hb hβ ℓ len oddℓ
  obtain ⟨n₁,tutte⟩ := sufficiently_large_bounded_tutte_separator β hβ 0
  obtain ⟨n₂,walkGap⟩ := large_class_degree_gap b β hb hβ ℓ oddℓ len
  obtain ⟨s,hs⟩ := exists_nat_ge ((96:ℝ)/β + (4/β)*(1+(0:ℕ)) + 0 + 4)
  obtain ⟨h,hh⟩ := exists_nat_ge (2/β)
  let B₀ := h+2*s₀+6+s
  let a := b/(8*ℓ)
  have lp : 0 < (ℓ:ℝ) := by exact_mod_cast (show 0<ℓ by omega)
  have ap : 0 < a := by dsimp [a];positivity
  obtain ⟨M,hM⟩ := exists_nat_gt (max (12/β) ((2*(B₀:ℝ)+2)/a))
  refine ⟨B₀,max (max n₀ n₁) (max n₂ M),?_⟩
  intro V _ G _ D Y c hc O hO i hn density odd cap order room ydef ys T tsize walks fails
  let n := Fintype.card V
  let W := augmentedClass c O i
  have n0 : n₀ ≤ n := (le_max_left ..).trans ((le_max_left ..).trans hn)
  have n1 : n₁ ≤ n := (le_max_right ..).trans ((le_max_left ..).trans hn)
  have n2 : n₂ ≤ n := (le_max_left ..).trans ((le_max_right ..).trans hn)
  have nM : M ≤ n := (le_max_right ..).trans ((le_max_right ..).trans hn)
  have cutoff := hM.trans_le (show (M:ℝ) ≤ n by exact_mod_cast nM)
  have bigN : 12 < β*n := by
    have := (div_lt_iff₀ hβ).mp ((le_max_left ..).trans_lt cutoff)
    linarith
  have kBig : 2*B₀+2 < D-W.card := by
    have t := (div_lt_iff₀ ap).mp ((le_max_right ..).trans_lt cutoff)
    have w := walkGap c hO i n2 density cap order room T tsize walks
    change a*n ≤ ((D-W.card:ℕ):ℝ) at w
    exact_mod_cast (show 2*(B₀:ℝ)+2 < ((D-W.card:ℕ):ℝ) by linarith)
  have aug := augmented_size c hO i
  change W.card = sz c i + evenClassIndicator (sz c i) at aug
  have wi : 12<W.card := by exact_mod_cast bigN.trans_le density
  have large : 5 ≤ sz c i := by unfold evenClassIndicator at aug;omega
  obtain ⟨S,A,B,F,c',sS,_,dis,cover,anti,ext,sizes,_,_,sub,few,supp,x,xa,z,zb,sx,sz',safe⟩ :=
    opposite c hc hO i n0 density odd cap order room ydef ys T tsize walks fails
  obtain ⟨par,bound⟩ := deficiency_of_opposite_shore_singletons c' ext sub few supp i
    (by rwa [sizes]) A B S dis cover anti xa zb sx sz' safe cap room
  rw [sizes] at par bound
  have only : W=cls c i := by
    apply (eq_of_subset_of_card_le (show cls c i ⊆ W from subset_union_left) _).symm
    change W.card ≤ sz c i
    simp only [evenClassIndicator,par,Nat.sub_self,add_zero] at aug
    exact aug.le
  let q := sz c i-1
  have qsize : q+1 = sz c i := by dsimp [q];omega
  have dens : β*n ≤ ((sz c i):ℝ) := by
    change β*n ≤ (W.card:ℝ) at density
    rw [only] at density
    exact density
  have nq : n ≤ h*q := by
    have qre : (q:ℝ)+1 = (sz c i:ℝ) := by exact_mod_cast qsize
    have d : β*n ≤ 2*(q:ℝ) := by linarith
    have r := (div_le_iff₀ hβ).mp hh
    have t := mul_le_mul_of_nonneg_right r (show 0 ≤ (q:ℝ) by positivity)
    have e : β*n ≤ β*((h:ℝ)*q) := by nlinarith
    exact_mod_cast ((le_of_mul_le_mul_left e hβ))
  have dn : D ≤ n := by omega
  have bdef : deficiency G D ≤ B₀ := by
    change q*deficiency G D ≤ D+q*(2*S.card+6) at bound
    have e := Nat.mul_le_mul_left q (show 2*S.card+6≤2*s₀+6 by omega)
    apply Nat.le_of_mul_le_mul_left _ (show 0<q by omega)
    change q*deficiency G D ≤ q*(h+2*s₀+6+s)
    nlinarith
  obtain ⟨X,xMore,xb⟩ := tutte c hc hO i ∅ 0 le_rfl (by simp) n1 density odd cap order room fails
  have xsmall : X.ncard ≤ s := by
    norm_num at xb hs
    exact_mod_cast xb.trans hs
  refine ⟨par,only,bdef,X,by dsimp [B₀];omega,xMore,?_⟩
  let Z := W ∪ separatorVertices W X
  have zcard := card_union_le W (separatorVertices W X)
  have xcard := (tutte_component_representatives (G := G) W ∅ X).1
  have sB : s ≤ B₀ := by dsimp [B₀];omega
  have gap : deficiency G D < D-(Z.card+0) := by dsimp [Z];omega
  change ∀ C : (requestGraph G Z ∅).ConnectedComponent, D-Z.card < (residualComponentVertices Z ∅ C).card
  intro C
  simpa only [add_zero] using residual_component_gt_of_deficiency
    (D := D) (d := 0) (E := ∅) (by simp) gap C

end Conformability
