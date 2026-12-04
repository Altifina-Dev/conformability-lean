import Conformability.LargeClassWalkGap
import Conformability.SingleLargeShore

namespace Conformability
open SimpleGraph Finset
open scoped Classical
open private cls sz from Conformability.SeparatorSwap
open private augmented_size from Conformability.Exchange

/-- Under the walk and extremality hypotheses a failed first matching
produces two anticomplete linear-sized shores. Outside the underlying
large class their complement has bounded cardinality. -/
theorem failed_first_matching_two_shores (b β : ℝ) (hb : 0 < b) (hβ : 0 < β) (ℓ : ℕ)
    (len : 3 ≤ ℓ) (oddℓ : Odd ℓ) :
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
      ∃ S A B : Finset V, S.card ≤ s₀ ∧ Disjoint S (cls c i) ∧ Disjoint A B ∧
        A ∪ B = (cls c i ∪ S)ᶜ ∧
        (b/(16*ℓ)) * Fintype.card V ≤ (A.card : ℝ) ∧
        (b/(16*ℓ)) * Fintype.card V ≤ (B.card : ℝ) ∧
        ∀ x ∈ A, ∀ y ∈ B, ¬G.Adj x y := by
  classical
  obtain ⟨s,hs⟩ := exists_nat_ge ((96:ℝ)/β + (4/β)*(1+(0:ℕ)) + 0 + 4)
  obtain ⟨N,ws⟩ := large_class_degree_gap b β hb hβ ℓ oddℓ len
  obtain ⟨M,sep⟩ := sufficiently_large_bounded_tutte_separator β hβ 0
  let a := b/(8*ℓ)
  have lp : 0 < (ℓ:ℝ) := by exact_mod_cast (show 0 < ℓ by omega)
  have ap : 0 < a := by dsimp [a];positivity
  obtain ⟨K,hK⟩ := exists_nat_gt (max ((4*(s:ℝ)+20)/a) (8/β))
  refine ⟨s+1,max (max N M) K,?_⟩
  intro V _ G _ D Y c hc O hO i hn density odd degree order room ydef ys T tsize walks fails
  let n := Fintype.card V
  let W := augmentedClass c O i
  let k := D-W.card
  have nN : N ≤ n := (le_max_left N M).trans ((le_max_left ..).trans hn)
  have nM : M ≤ n := (le_max_right N M).trans ((le_max_left ..).trans hn)
  have nK : K ≤ n := (le_max_right ..).trans hn
  have thr := hK.trans_le (show (K:ℝ) ≤ n by exact_mod_cast nK)
  have big : 4*(s:ℝ)+20 < a*n := by
    have := (div_lt_iff₀ ap).mp ((le_max_left ..).trans_lt thr)
    linarith
  have wi : 8 < β*n := by
    have := (div_lt_iff₀ hβ).mp ((le_max_right ..).trans_lt thr)
    linarith
  have kr : a*n ≤ (k:ℝ) := ws c hO i nN density degree order room T tsize walks
  have ki : 4*s+20 < k := by exact_mod_cast big.trans_le kr
  have aug : W.card = sz c i + evenClassIndicator (sz c i) := augmented_size c hO i
  have ar : 8 < (W.card:ℝ) := wi.trans_le density
  have ai : 8 < W.card := by exact_mod_cast ar
  have large : 3 ≤ sz c i := by unfold evenClassIndicator at aug;omega
  obtain ⟨X,more,bound⟩ := sep c hc hO i ∅ 0 le_rfl (by simp) nM density odd degree order room fails
  let X' := separatorVertices W X
  obtain ⟨xc,R,rep,rc⟩ := tutte_component_representatives (G := G) W ∅ X
  have xr : (X.ncard : ℝ) ≤ s := by
    norm_num at bound hs
    exact bound.trans hs
  have xsmall : X'.card ≤ s := by rw [show X'.card=X.ncard from xc];exact_mod_cast xr
  have mass := (extremal_class_sizes Y c hc room i).2
  change sz c i+D+deficiency G D ≤ n+evenClassIndicator (sz c i) at mass
  have cost : deficiency G D ≤ k+1 := by
    change n+1 ≤ 2*D at order
    dsimp [k];unfold evenClassIndicator at mass aug;omega
  let Z := W ∪ X'
  have nz : Z.card ≤ W.card+X'.card := card_union_le _ _
  have gap : deficiency G D < 2*(D-Z.card-1) := by dsimp [k] at ki cost;omega
  have reps : X'.card+2 ≤ R.card := by rw [show X'.card=X.ncard from xc,rc];exact more
  obtain ⟨A,B,dis,cover,left,right,none⟩ := single_large_class_shores c hc hO degree order room ydef ys
    i large X' R rep reps gap
  let I := cls c i
  let S := Z \ I
  have sub : I ⊆ Z := subset_trans (show I ⊆ W from subset_union_left) subset_union_left
  have count : S.card ≤ s+1 := by
    have := card_sdiff_add_card_eq_card sub
    change S.card+I.card=Z.card at this
    change W.card=I.card+evenClassIndicator I.card at aug
    unfold evenClassIndicator at aug
    omega
  have double : k ≤ 2*(D-Z.card) := by dsimp [k] at *;omega
  have dreal : (k:ℝ) ≤ 2*((D-Z.card:ℕ):ℝ) := by exact_mod_cast double
  have bnd : b/(16*ℓ)*n ≤ ((D-Z.card:ℕ):ℝ) := by
    have eq : b/(16*(ℓ:ℝ))=a/2 := by dsimp [a];ring
    rw [eq]
    linarith
  refine ⟨S,A,B,count,Finset.disjoint_left.mpr (fun _ q => (mem_sdiff.mp q).2),dis,?_,
    bnd.trans (by exact_mod_cast left),bnd.trans (by exact_mod_cast right),none⟩
  rw [show cls c i ∪ S=Z from union_sdiff_of_subset sub]
  exact cover
end Conformability
