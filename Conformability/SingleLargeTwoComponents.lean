import Conformability.TerminalComponents

namespace Conformability
open SimpleGraph Finset
open scoped Classical
open private cls sz from Conformability.SeparatorSwap

private theorem card_le_two_of_three {U : Type*} [Finite U]
    (few : ∀ a b c : U, a=b ∨ a=c ∨ b=c) : Nat.card U ≤ 2 := by
  classical
  let _ := Fintype.ofFinite U
  rw [Nat.card_eq_fintype_card,←card_univ]
  by_cases two : 1<(univ : Finset U).card
  · obtain ⟨a,_,b,_,ab⟩ := one_lt_card.mp two
    apply (card_le_card (t := {a,b}) _).trans card_le_two
    intro z _
    rcases (few a b z).resolve_left ab with e|e <;> simp [←e]
  · omega

private theorem odd_components_iso {U V : Type*} {G : SimpleGraph U} {H : SimpleGraph V}
    (iso : G ≃g H) : G.oddComponents.ncard=H.oddComponents.ncard := by
  classical
  let e := iso.connectedComponentEquiv
  have preserve (C : G.ConnectedComponent) : C ∈ G.oddComponents ↔ e C ∈ H.oddComponents := by
    have card := Nat.card_congr (C.isoEquivSupp iso)
    rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq] at card
    change Odd C.supp.ncard ↔ Odd (e C).supp.ncard
    rw [card]
  have sub : G.oddComponents ≃ H.oddComponents := e.subtypeEquiv preserve
  simpa only [Nat.card_coe_set_eq] using Nat.card_congr sub

/-- A failed matching for the first large color can occur only when deleting
the class leaves exactly two odd connected components, each strictly larger
than the degree minus the class size. The graph has bounded total deficiency. -/
theorem failed_first_matching_two_odd_components (b β : ℝ) (hb : 0 < b) (hβ : 0 < β)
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
      sz c i%2=1 ∧ augmentedClass c O i=cls c i ∧ deficiency G D≤B₀ ∧
        let W := augmentedClass c O i
        let K := requestGraph G W ∅
        Nat.card K.ConnectedComponent=2 ∧ K.oddComponents.ncard=2 ∧
          ∀ C : K.ConnectedComponent, D-W.card < (residualComponentVertices W ∅ C).card := by
  classical
  obtain ⟨B₀,n₀,obs⟩ := failed_first_matching_large_components b β hb hβ ℓ len oddℓ
  obtain ⟨n₁,hgap⟩ := large_class_degree_gap b β hb hβ ℓ oddℓ len
  let a := b/(8*ℓ)
  have lp : 0 < (ℓ:ℝ) := by exact_mod_cast (show 0<ℓ by omega)
  have ap : 0 < a := by dsimp [a];positivity
  obtain ⟨M,hM⟩ := exists_nat_gt (max (8/β) ((3*(B₀:ℝ)+8)/a))
  refine ⟨B₀,max (max n₀ n₁) M,?_⟩
  intro V _ G _ D Y c hc O hO i hn density odd cap order room ydef ys T tsize walks fails
  let n := Fintype.card V
  let W := augmentedClass c O i
  let K := requestGraph G W ∅
  have n0 : n₀ ≤ n := (le_max_left ..).trans ((le_max_left ..).trans hn)
  have n1 : n₁ ≤ n := (le_max_right ..).trans ((le_max_left ..).trans hn)
  have nM : M ≤ n := (le_max_right ..).trans hn
  have cutoff := hM.trans_le (show (M:ℝ) ≤ n by exact_mod_cast nM)
  obtain ⟨par,eq,defb,X,small,more,supply⟩ := obs c hc hO i n0 density odd cap order room
    ydef ys T tsize walks fails
  change W=cls c i at eq
  have wi : 8 < W.card := by
    have g := (div_lt_iff₀ hβ).mp ((le_max_left ..).trans_lt cutoff)
    change β*n ≤ (W.card:ℝ) at density
    exact_mod_cast (show (8:ℝ)<W.card by linarith)
  have large : 5 ≤ sz c i := by rw [eq] at wi;change 8<sz c i at wi;omega
  have kbig : 3*B₀+8 < D-W.card := by
    have t := (div_lt_iff₀ ap).mp ((le_max_right ..).trans_lt cutoff)
    have w := hgap c hO i n1 density cap order room T tsize walks
    change a*n ≤ ((D-W.card:ℕ):ℝ) at w
    exact_mod_cast (show 3*(B₀:ℝ)+8 < ((D-W.card:ℕ):ℝ) by linarith)
  let X' := separatorVertices W X
  obtain ⟨xs,R,rep,rc⟩ := tutte_component_representatives (G := G) W ∅ X
  change X'.card=X.ncard at xs
  have gap : deficiency G D+2*X'.card+4≤D-sz c i := by
    rw [eq] at kbig
    change 3*B₀+8<D-sz c i at kbig
    omega
  change ∀ C : (requestGraph G (W ∪ X') ∅).ConnectedComponent,
    D-(W ∪ X').card < (residualComponentVertices (W ∪ X') ∅ C).card at supply
  have few := at_most_two_ample_components c hc room order i large par X' gap (by rwa [←eq])
  rw [←eq] at few
  have upper := card_le_two_of_three few
  have total := component_count_of_representatives rep
  have rc' : X.ncard+2≤R.card := rc ▸ more
  change R.card≤Nat.card (requestGraph G (W ∪ X') ∅).ConnectedComponent at total
  have empty : X=∅ := (Set.ncard_eq_zero (s := X) (Set.toFinite X)).mp (by omega)
  subst X
  have xe : X'=∅ := by simp [X',separatorVertices]
  rw [xe,union_empty] at upper supply
  rw [Subgraph.deleteVerts_empty] at more
  simp only [Set.ncard_empty,zero_add] at more
  have pass : 2 ≤ K.oddComponents.ncard := more.trans_eq (odd_components_iso Subgraph.topIso)
  have prune : K.oddComponents.ncard ≤ Nat.card K.ConnectedComponent :=
    (Set.ncard_le_ncard (Set.subset_univ _)).trans_eq (Set.ncard_univ _)
  have u : Nat.card K.ConnectedComponent ≤ 2 := upper
  have cards : Nat.card K.ConnectedComponent=2 := by omega
  have odds : K.oddComponents.ncard=2 := by omega
  exact ⟨par,eq,defb,cards,odds,supply⟩

end Conformability
