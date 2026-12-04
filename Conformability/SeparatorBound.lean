import Conformability.SeparatorSwap
import Conformability.LargeMatchings

namespace Conformability
open SimpleGraph Finset
open scoped Classical
open private cls sz aug from Conformability.SeparatorSwap

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}

/-- Source-class vertices adjacent to no member of a representative's
original class other than the representative itself. -/
noncomputable def replacementVertices (c : G.Coloring (Fin (D+1))) (i : Fin (D+1)) (r : V) :=
  (cls c i).filter (fun x => ∀ w, c w = c r → w ≠ r → ¬ G.Adj x w)

omit [Fintype V] in
private theorem choose_outside {U T : Finset V} (h : U.card < T.card) :
    ∃ v ∈ T, v ∉ U := Finset.not_subset.mp fun sub => (Nat.not_le_of_lt h) (card_le_card sub)

/-- The finite counting and recoloring step in the separator argument.
The first budget counts representatives having too few replacements.
The two degree bounds count which representatives the target class and
the first representative can exclude. -/
theorem separator_bound_from_representatives {Y : Finset V} (c : G.Coloring (Fin (D+1)))
    (hc : ExtremalSaturated Y c) {i j : Fin (D+1)} (ij : i ≠ j) (gap : aug c j + 2 < aug c i)
    (R B : Finset V) (xsize a b d : ℕ) (reps : xsize + 2 ≤ R.card)
    (outside : ∀ r ∈ R, c r ≠ i) (bad : B.card ≤ a) (target : (cls c j).card ≤ b)
    (repl : ∀ r ∈ R, r ∉ B → 4 ≤ (replacementVertices c i r).card)
    (avoid : ∀ w ∈ cls c j, (R.filter (fun r => r = w ∨ G.Adj r w)).card ≤ 1+d)
    (others : ∀ r ∈ R, (R.filter (fun w => G.Adj r w)).card ≤ d) :
    xsize ≤ a + b*(1+d) + d + 4 := by
  classical
  by_contra! hbig
  obtain ⟨F,sub,hF,support⟩ := exists_two_support_witnesses c hc.1
  let row (w : V) := R.filter (fun r => r = w ∨ G.Adj r w)
  let blocked := (cls c j).biUnion row
  let T := (B ∪ F) ∪ blocked
  have count : blocked.card ≤ b * (1+d) := calc
    _ ≤ ∑ w ∈ cls c j, (row w).card := card_biUnion_le
    _ ≤ ∑ _ ∈ cls c j, (1+d) := sum_le_sum avoid
    _ = _ := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ target
  have countT : T.card ≤ a + 2 + b*(1+d) := by
    have := card_union_le (B ∪ F) blocked
    have := card_union_le B F
    dsimp [T]
    omega
  have free (r : V) (rR : r ∈ R) (h : r ∉ T) :
      r ∉ B ∧ r ∉ F ∧ c r ≠ j ∧ ∀ w, c w = j → ¬ G.Adj r w := by
    have sep : r ∉ blocked := fun z => h (mem_union_right _ z)
    have clear (w : V) (cw : c w = j) (conf : r = w ∨ G.Adj r w) : False :=
      sep (mem_biUnion.mpr ⟨w,mem_filter.mpr ⟨mem_univ _,cw⟩,mem_filter.mpr ⟨rR,conf⟩⟩)
    exact ⟨fun z => h (mem_union_left _ (mem_union_left _ z)),
      fun z => h (mem_union_left _ (mem_union_right _ z)),fun eq => clear r eq (Or.inl rfl),
      fun w cw a => clear w cw (Or.inr a)⟩
  obtain ⟨u,uR,uT⟩ := choose_outside (show T.card < R.card by omega)
  obtain ⟨uB,uF,uj,ujoin⟩ := free u uR uT
  let N := R.filter (fun v => G.Adj u v)
  have sizeN : N.card ≤ d := others u uR
  let forbid := T ∪ insert u N
  have count' : forbid.card < R.card := by
    have h₁ := card_union_le T (insert u N)
    have h₂ := card_insert_le u N
    dsimp [forbid]
    omega
  obtain ⟨v,vR,vClear⟩ := choose_outside count'
  have vT : v ∉ T := fun h => vClear (mem_union_left _ h)
  have uv : u ≠ v := fun eq => vClear (mem_union_right _ (mem_insert.mpr (.inl eq.symm)))
  have ind : ¬ G.Adj u v := fun h =>
    vClear (mem_union_right _ (mem_insert_of_mem (mem_filter.mpr ⟨vR,h⟩)))
  obtain ⟨vB,vF,vj,vjoin⟩ := free v vR vT
  have plentyU := repl u uR uB
  have plentyV := repl v vR vB
  obtain ⟨x,hx,xF⟩ := choose_outside (show F.card < (replacementVertices c i u).card by omega)
  have ban := card_insert_le x F
  obtain ⟨y,hy,yClear⟩ := choose_outside
    (show (insert x F).card < (replacementVertices c i v).card by omega)
  have xy : x ≠ y := fun eq => yClear (mem_insert.mpr (.inl eq.symm))
  have yF : y ∉ F := fun h => yClear (mem_insert_of_mem h)
  obtain ⟨xc,xrep⟩ := mem_filter.mp hx
  obtain ⟨yc,yrep⟩ := mem_filter.mp hy
  exact no_double_representative_exchange c hc sub support ij gap uv xy
    (mem_filter.mp xc).2 (mem_filter.mp yc).2 (outside u uR) (outside v vR)
    uj vj uF vF xF yF ind ujoin vjoin xrep yrep

end Conformability
