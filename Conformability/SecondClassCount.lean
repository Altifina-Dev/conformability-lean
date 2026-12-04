import Conformability.BoundedTutteAsymptotic

/-! Counting a second large class in the residual obstruction of Theorem 3.8. -/

namespace Conformability
open Finset SimpleGraph
open scoped Classical
open private cls sz from Conformability.SeparatorSwap
open private augmented_size from Conformability.Exchange

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}

/-- Two distinguished classes consume their full sizes. Every other
nonempty class consumes one vertex, and every other even class one more. -/
theorem two_augmented_class_budget {Y : Finset V} (c : G.Coloring (Fin (D+1)))
    (hc : ExtremalSaturated Y c) {O : V → Finset (Fin (D+1))} (hO : LegalOmissions c O)
    {i j : Fin (D+1)} (ij : i ≠ j) (room : D+1+deficiency G D ≤ Fintype.card V) :
    (augmentedClass c O i).card + (augmentedClass c O j).card + D + deficiency G D ≤
      Fintype.card V + 5 := by
  classical
  let L := (univ.erase i).erase j
  have ji : j ∈ univ.erase i := by simp [ij.symm]
  have sizes : ∑ l, sz c l = Fintype.card V := sum_colorClassSize _
  have base (f : Fin (D+1) → ℕ) :
      ∑ l ∈ L, f l + f j + f i = ∑ l, f l := by
    rw [show (∑ l ∈ L, f l) + f j = ∑ l ∈ univ.erase i, f l from
      (univ.erase i).sum_erase_add f ji,univ.sum_erase_add _ (mem_univ i)]
  have sumS := base (sz c)
  have sumI := base (fun l => evenClassIndicator (sz c l))
  rw [sizes] at sumS
  rw [hc.1.1] at sumI
  have bl : L.card+1 = D := by
    have := card_erase_add_one ji
    simpa [L] using this
  have minimum (l : Fin (D+1)) (_ : l ∈ L) : 1 + evenClassIndicator (sz c l) ≤ sz c l := by
    have p : 0 < sz c l := (extremal_class_sizes Y c hc room l).1
    unfold evenClassIndicator
    omega
  have low := sum_le_sum minimum
  rw [sum_add_distrib] at low
  simp only [sum_const,Nat.nsmul_eq_mul,mul_one] at low
  have ai : (augmentedClass c O i).card = sz c i + evenClassIndicator (sz c i) := augmented_size c hO i
  have aj : (augmentedClass c O j).card = sz c j + evenClassIndicator (sz c j) := augmented_size c hO j
  have small (l : Fin (D+1)) : evenClassIndicator (sz c l) ≤ 1 := Nat.sub_le _ _
  have := small i
  have := small j
  omega

/-- Count the edges from a second class into the first. Each source
vertex contributes one ordinary incidence or else its incident edges
are all charged to the global repeated-neighbor budget. -/
theorem second_class_incidence_budget {Y : Finset V} (c : G.Coloring (Fin (D+1)))
    (hc : ExtremalSaturated Y c) {i j : Fin (D+1)} (large : 7 ≤ sz c i)
    (degree : ∀ v, G.degree v ≤ D) (order : D ≤ Fintype.card V)
    (room : deficiency G D ≤ Fintype.card V) :
    (∑ v ∈ cls c j, ((classNeighbors c v i).card + (D-G.degree v))) ≤ 10*Fintype.card V := by
  classical
  let I := cls c i
  let J := cls c j
  let f (x : V) := (classNeighbors c x j).card
  let g (v : V) := (repeatedNeighbors c i v).card
  have frow (x : V) : f x = ∑ v ∈ J, (if G.Adj x v then 1 else 0) := by
    rw [← card_filter]
    apply congrArg Finset.card
    ext v
    simp [J,cls,classNeighbors,G.mem_neighborFinset,and_comm]
  have back (v : V) : (classNeighbors c v i).card = ∑ x ∈ I, (if G.Adj x v then 1 else 0) := by
    rw [← card_filter]
    apply congrArg Finset.card
    ext x
    simp only [I,cls,classNeighbors,mem_filter,mem_univ,true_and,G.mem_neighborFinset]
    exact ⟨fun h => ⟨h.2,h.1.symm⟩,fun h => ⟨h.2.symm,h.1⟩⟩
  have big (v : V) (hv : v ∈ J) : g v =
      ∑ x ∈ I, (if G.Adj x v ∧ 2 ≤ f x then 1 else 0) := by
    rw [← card_filter]
    have ej := (mem_filter.mp hv).2
    change ((cls c i).filter _).card = _
    simp only [ej,f,I]
  have inc : (∑ v ∈ J, g v) ≤ 8*Fintype.card V :=
    (sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _).trans
      (repeated_neighbor_budget c hc i large degree order)
  have ac (x : V) : f x ≤ 1 + ∑ v ∈ J, (if G.Adj x v ∧ 2 ≤ f x then 1 else 0) := by
    by_cases h : 2 ≤ f x
    · simp [h,← frow]
    · omega
  have cnt := sum_le_sum (s := I) (fun x _ => ac x)
  rw [sum_add_distrib,sum_comm (s := I) (t := J)] at cnt
  simp only [sum_const,Nat.nsmul_eq_mul,mul_one] at cnt
  have allbig : (∑ v ∈ J, ∑ x ∈ I, (if G.Adj x v ∧ 2 ≤ f x then 1 else 0)) = ∑ v ∈ J, g v :=
    sum_congr rfl fun v hv => (big v hv).symm
  have edges : (∑ v ∈ J, (classNeighbors c v i).card) = ∑ x ∈ I, f x := by
    simp_rw [back]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => (frow _).symm
  rw [allbig] at cnt
  have ds : (∑ v ∈ J, (D-G.degree v)) ≤ deficiency G D :=
    sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have small := card_le_univ I
  change (∑ v ∈ J, _) ≤ _
  rw [sum_add_distrib,edges]
  omega

end Conformability
