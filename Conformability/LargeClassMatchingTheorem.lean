import Conformability.TerminalTwoShoreContradiction
import Conformability.MultipleLargeMatchings

namespace Conformability
open SimpleGraph Finset
open scoped Classical
open private cls sz from Conformability.SeparatorSwap
open private lift_request_matching from Conformability.LargeMatchings

/-- Theorem 3.8 of the 3 December manuscript. Every legal omission
assignment of an extremal coloring admits pairwise edge-disjoint perfect
matchings for all its large requested colors. -/
theorem large_class_matching_theorem (b β : ℝ) (hb : 0 < b) (hβ : 0 < β)
    (ℓ : ℕ) (len : 3 ≤ ℓ) (oddℓ : Odd ℓ) :
    ∃ η : ℝ, 0<η ∧ ∃ n₀ : ℕ,
      ∀ {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
      {D : ℕ} {Y : Finset V} (c : G.Coloring (Fin (D+1))),
      ExtremalSaturated Y c → n₀≤Fintype.card V → Odd (Fintype.card V) →
      (∀ v, G.degree v≤D) → Fintype.card V+1≤2*D → D+1+deficiency G D≤Fintype.card V →
      (∀ y ∈ Y, G.degree y<D) → (2≤Y.card ∨ ∀ y, G.degree y<D → y∈Y) →
      (∃ O : V → Finset (Fin (D+1)), LegalOmissions c O) ∧
      ∀ O : V → Finset (Fin (D+1)), LegalOmissions c O → ∀ T : Finset V,
        (1-η)*Fintype.card V ≤ (T.card : ℝ) →
        (∀ x y : T, b*(Fintype.card V : ℝ)^(ℓ-1) ≤ (((G.induce (T : Set V)).finsetWalkLength ℓ x y).card : ℝ)) →
        ∃ M, DisjointRequestMatchings G (augmentedClass c O)
          (univ.filter (fun i => β*Fintype.card V ≤ ((augmentedClass c O i).card : ℝ))) M := by
  classical
  obtain ⟨_,N,failure⟩ := failed_first_matching_two_odd_components b β hb hβ ℓ len oddℓ
  obtain ⟨N',many⟩ := disjoint_matchings_of_multiple_large_classes β hβ
  obtain ⟨N'',gap⟩ := large_class_degree_gap b β hb hβ ℓ oddℓ len
  obtain ⟨m,hm⟩ := exists_nat_gt (8/β)
  refine ⟨β/4,by positivity,max (max N N') (max N'' m),?_⟩
  intro V _ G _ D Y c hc hn odd cap order room yd ys
  refine ⟨exists_legal_omissions c hc.1 yd,?_⟩
  intro O legal T mixing walks
  let n := Fintype.card V
  have nN : N≤n := (le_max_left ..).trans ((le_max_left ..).trans hn)
  have nN' : N'≤n := (le_max_right ..).trans ((le_max_left ..).trans hn)
  have nN'' : N''≤n := (le_max_left ..).trans ((le_max_right ..).trans hn)
  have nM : m≤n := (le_max_right ..).trans ((le_max_right ..).trans hn)
  have strong : 8<β*n := by
    have := (div_lt_iff₀ hβ).mp (hm.trans_le (show (m:ℝ)≤n by exact_mod_cast nM))
    linarith
  have ratio : (Tᶜ.card:ℝ) ≤ β/4*n := by
    have sum := card_add_card_compl T
    have real' : (T.card:ℝ)+(Tᶜ.card:ℝ)=n := by exact_mod_cast sum
    change (1-β/4)*n≤(T.card:ℝ) at mixing
    linarith
  let L := univ.filter (fun i => β*n≤((augmentedClass c O i).card:ℝ))
  have substantial (i) (hi : i∈L) := (mem_filter.mp hi).2
  by_cases size : 2≤L.card
  · exact many c hc legal nN' odd cap order room L size substantial
  by_cases em : L=∅
  · refine ⟨fun _ => ⊥,?_⟩
    change DisjointRequestMatchings G _ L _
    simp [em,DisjointRequestMatchings]
  obtain ⟨i,li⟩ := card_eq_one.mp (show L.card=1 by have := card_pos.mpr (nonempty_iff_ne_empty.mpr em);omega)
  have hi : i∈L := li ▸ mem_singleton_self i
  have dens := substantial i hi
  let W := augmentedClass c O i
  have existsM : ∃ P : (requestGraph G W ∅).Subgraph, P.IsPerfectMatching := by
    by_contra! no
    obtain ⟨par,w,_,num,odds,ample⟩ := failure c hc legal i nN dens odd cap order room yd ys T ratio walks no
    change W=cls c i at w
    have lg : 5 ≤ sz c i := by
      have wi : 8<W.card := by exact_mod_cast strong.trans_le dens
      rw [w] at wi;change 8<sz c i at wi;omega
    have dk := gap c legal i nN'' dens cap order room T ratio walks
    have dn : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
    have ℓpos : 0 < (ℓ:ℝ) := by exact_mod_cast (show 0<ℓ by omega)
    have kr : 0 < ((D-W.card:ℕ):ℝ) :=
      (show 0<b/(8*ℓ)*(n:ℝ) by positivity).trans_le dk
    have ki : 0<D-W.card := by exact_mod_cast kr
    change Nat.card (requestGraph G W ∅).ConnectedComponent=2 at num
    change (requestGraph G W ∅).oddComponents.ncard=2 at odds
    change ∀ C : (requestGraph G W ∅).ConnectedComponent, D-W.card<(residualComponentVertices W ∅ C).card at ample
    rw [w] at num odds ample ki
    have id : sz c i≤D := by change 0<D-sz c i at ki;omega
    exact terminal_two_odd_components_impossible c hc i lg id par odd cap order room num odds ample
  obtain ⟨P,hP⟩ := existsM
  obtain ⟨M,matched,verts,_⟩ := lift_request_matching hP
  refine ⟨fun _ => M,?_,?_⟩
  · intro j hj
    change j∈L at hj
    rw [li,mem_singleton] at hj
    subst j;exact ⟨matched,verts⟩
  · intro j hj k hk ne
    change j∈L at hj
    change k∈L at hk
    rw [li,mem_singleton] at hj hk
    exact False.elim (ne (hj.trans hk.symm))
end Conformability
