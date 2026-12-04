import Conformability.Statements
import Mathlib.Tactic.Linarith

/-! Extremal saturated colorings and their class sizes (Lemma 3.6). -/

namespace Conformability

open Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {D : ℕ}

private abbrev cls (c : G.Coloring (Fin (D+1))) (i : Fin (D+1)) :=
  univ.filter (fun v => c v = i)

private abbrev sz (c : G.Coloring (Fin (D+1))) (i : Fin (D+1)) := (cls c i).card

/-- An even vertex class needs one omission; an odd one needs none. -/
def evenClassIndicator (n : ℕ) : ℕ := 1 - n % 2

/-- Saturation fixes the number of even classes. Every even class leaves
at least one allowed omission vertex in the prescribed set. -/
def SaturatedSupported [DecidableRel G.Adj] (Y : Finset V) (c : G.Coloring (Fin (D+1))) : Prop :=
  (∑ i, evenClassIndicator (sz c i)) = deficiency G D ∧
    ∀ i, sz c i % 2 = 0 → ∃ y ∈ Y, c y ≠ i

def augmentedPotential (c : G.Coloring (Fin (D+1))) : ℕ :=
  ∑ i, (sz c i + evenClassIndicator (sz c i)) ^ 2

def emptyClassCount (c : G.Coloring (Fin (D+1))) : ℕ :=
  ∑ i, if sz c i = 0 then 1 else 0

/-- Minimize the augmented potential, then minimize the number of empty classes. -/
def ExtremalSaturated [DecidableRel G.Adj] (Y : Finset V) (c : G.Coloring (Fin (D+1))) : Prop :=
  SaturatedSupported Y c ∧ ∀ c' : G.Coloring (Fin (D+1)), SaturatedSupported Y c' →
    augmentedPotential c ≤ augmentedPotential c' ∧
      (augmentedPotential c = augmentedPotential c' → emptyClassCount c ≤ emptyClassCount c')

private theorem size_sum (c : G.Coloring (Fin (D+1))) : ∑ i, sz c i = Fintype.card V :=
  sum_colorClassSize (fun v => c v)

private theorem move_part (c : G.Coloring (Fin (D+1))) {i j : Fin (D+1)} (hij : i ≠ j)
    (hi : sz c i = 0) (A : Finset V) (hA : A ⊆ cls c j) :
    ∃ c' : G.Coloring (Fin (D+1)),
      (∀ v, c' v = if v ∈ A then i else c v) ∧ sz c' i = A.card ∧
      sz c' j = sz c j - A.card ∧ ∀ l, l ≠ i → l ≠ j → sz c' l = sz c l := by
  classical
  have no_i (v : V) : c v ≠ i := by
    intro hv
    have hpos := Finset.card_pos.mpr (show (cls c i).Nonempty from ⟨v, by simpa using hv⟩)
    exact (Nat.ne_of_gt hpos) hi
  have old (v) (hv : v ∈ A) : c v = j := (mem_filter.mp (hA hv)).2
  let c' : G.Coloring (Fin (D+1)) := SimpleGraph.Coloring.mk
    (fun v => if v ∈ A then i else c v) (by
      intro u v huv
      by_cases hu : u ∈ A <;> by_cases hv : v ∈ A <;> simp only [hu,hv,↓reduceIte]
      · exact False.elim (c.valid huv ((old _ hu).trans (old _ hv).symm))
      · exact (no_i _).symm
      · exact no_i _
      · exact c.valid huv)
  have val (v) : c' v = if v ∈ A then i else c v := rfl
  refine ⟨c',val,?_,?_,?_⟩
  · apply congrArg Finset.card
    ext v
    by_cases h : v ∈ A <;> simp [cls, val, h, no_i]
  · rw [← card_sdiff_of_subset hA]
    apply congrArg Finset.card
    ext v
    by_cases h : v ∈ A <;> simp [cls, val, h, hij]
  · intro l hli hlj
    apply congrArg Finset.card
    ext v
    by_cases h : v ∈ A
    · simp [cls, val, h, old v h, Ne.symm hli, Ne.symm hlj]
    · simp [cls, val, h]

private theorem changed_sum {I : Type*} [Fintype I] {i j : I} (hij : i ≠ j)
    (s t : I → ℕ) (f : ℕ → ℕ) (h : ∀ l, l ≠ i → l ≠ j → t l = s l) :
    (∑ l, f (t l)) + f (s i) + f (s j) = (∑ l, f (s l)) + f (t i) + f (t j) := by
  classical
  let R := (univ.erase i).erase j
  have hj : j ∈ univ.erase i := by simp [hij.symm]
  have split (p : I → ℕ) :
      ∑ l, f (p l) = (∑ l ∈ R, f (p l)) + f (p j) + f (p i) := by
    rw [show (∑ l ∈ R, f (p l)) + f (p j) = ∑ l ∈ univ.erase i, f (p l) from
      (univ.erase i).sum_erase_add _ hj, univ.sum_erase_add _ (mem_univ i)]
  have same : (∑ l ∈ R, f (t l)) = ∑ l ∈ R, f (s l) := by
    apply sum_congr rfl
    intro l hl
    obtain ⟨hj',hi',_⟩ := (show l ≠ j ∧ l ≠ i ∧ True by simpa [R] using hl)
    rw [h l hi' hj']
  rw [split s, split t, same]
  omega

private theorem move_from_large [DecidableRel G.Adj] {Y : Finset V}
    (c : G.Coloring (Fin (D+1))) (hc : ExtremalSaturated Y c)
    {i j : Fin (D+1)} (hi : sz c i = 0) (hj : 3 ≤ sz c j) : False := by
  classical
  have ij : i ≠ j := by rintro rfl; omega
  have even_i : sz c i % 2 = 0 := by omega
  have support := hc.1.2
  obtain ⟨w,hw,_⟩ := support i even_i
  let t := if sz c j % 2 = 0 then 2 else 1
  have part : ∃ A ⊆ cls c j, A.card = t ∧ ∃ y ∈ Y, c y ≠ j ∨ y ∈ A := by
    by_cases hjp : sz c j % 2 = 0
    · obtain ⟨A,hA,h₂⟩ := exists_subset_card_eq (show 2 ≤ (cls c j).card from
        Nat.le_trans (by decide : 2 ≤ 3) hj)
      obtain ⟨y,hy,hy'⟩ := support j hjp
      exact ⟨A,hA,by simpa [t,hjp] using h₂,y,hy,Or.inl hy'⟩
    · by_cases hwj : c w = j
      · exact ⟨{w},singleton_subset_iff.mpr (by simpa using hwj),by simp [t,hjp],
          w,hw,Or.inr (mem_singleton_self _)⟩
      · obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (cls c j).card from
          Nat.lt_of_lt_of_le (by decide : 0 < 3) hj)
        exact ⟨{x},singleton_subset_iff.mpr hx,by simp [t,hjp],w,hw,Or.inl hwj⟩
  obtain ⟨A,hA,hsize,y,hy,hy'⟩ := part
  obtain ⟨c',val,si,sj,rest⟩ := move_part c ij hi A hA
  have sums := changed_sum ij (sz c) (sz c') (h := rest)
  have satcount : (∑ l, evenClassIndicator (sz c' l)) = deficiency G D := by
    have h := sums evenClassIndicator
    rw [hc.1.1] at h
    have balances : evenClassIndicator (sz c' i) + evenClassIndicator (sz c' j) =
        evenClassIndicator (sz c i) + evenClassIndicator (sz c j) := by
      rw [si,sj,hi,hsize]
      unfold evenClassIndicator
      by_cases hjp : sz c j % 2 = 0 <;> simp [t,hjp] <;> omega
    omega
  have sat : SaturatedSupported Y c' := by
    refine ⟨satcount, ?_⟩
    intro l hel
    by_cases hli : l = i
    · subst l
      have hjp : sz c j % 2 = 0 := by
        by_contra hn
        simp [si,hsize,t,hn] at hel
      obtain ⟨z,hz,hz'⟩ := support j hjp
      have hza : z ∉ A := fun h => hz' (mem_filter.mp (hA h)).2
      have hzi : c z ≠ i := by
        intro h
        have := Finset.card_pos.mpr (show (cls c i).Nonempty from ⟨z,by simpa using h⟩)
        exact (Nat.ne_of_gt this) hi
      exact ⟨z,hz,by simpa [val,hza] using hzi⟩
    by_cases hlj : l = j
    · subst l
      refine ⟨y,hy,?_⟩
      rw [val]
      split_ifs with h
      · exact ij
      · exact hy'.resolve_right h
    obtain ⟨z,hz,hz'⟩ := support l (by rwa [← rest l hli hlj])
    refine ⟨z,hz,?_⟩
    rw [val]
    split_ifs
    · exact fun eq => hli eq.symm
    · exact hz'
  obtain ⟨least,tie⟩ := hc.2 c' sat
  have pot := sums (fun s => (s + evenClassIndicator s)^2)
  change augmentedPotential c' + _ + _ = augmentedPotential c + _ + _ at pot
  rw [si,sj,hi,hsize] at pot
  by_cases hjp : sz c j % 2 = 0
  · have hh : 4 ≤ sz c j := by omega
    simp [t, hjp, evenClassIndicator, show (sz c j - 2) % 2 = 0 by omega] at pot
    have eq : sz c j - 2 + 1 + 1 = sz c j := by omega
    nlinarith
  · have hmod : sz c j % 2 = 1 := by omega
    have odd : sz c j - 1 + 1 = sz c j := by omega
    simp [t,evenClassIndicator,hmod,show (sz c j - 1) % 2 = 0 by omega,odd] at pot
    have hpot : augmentedPotential c = augmentedPotential c' := by omega
    have bound := tie hpot
    have emp := sums (fun s => if s = 0 then 1 else 0)
    change emptyClassCount c' + _ + _ = emptyClassCount c + _ + _ at emp
    rw [si,sj,hi,hsize] at emp
    simp [t,hjp, show sz c j ≠ 0 by omega, show sz c j - 1 ≠ 0 by omega] at emp
    omega

/-- Lemma 3.6. Saturation and the order bound make every class nonempty in
an extremal coloring, and bound its size according to parity. -/
theorem extremal_class_sizes [DecidableRel G.Adj] (Y : Finset V)
    (c : G.Coloring (Fin (D+1))) (hc : ExtremalSaturated Y c)
    (room : D+1 + deficiency G D ≤ Fintype.card V) :
    ∀ i, 0 < colorClassSize (fun v => c v) i ∧
      colorClassSize (fun v => c v) i + D + deficiency G D ≤
        Fintype.card V + evenClassIndicator (colorClassSize (fun v => c v) i) := by
  classical
  have positive (i : Fin (D+1)) : 0 < sz c i := by
    by_contra! hi
    have hi' : sz c i = 0 := by omega
    by_cases allsmall : ∀ j, sz c j ≤ 2
    · have hlt : (∑ j, sz c j) < ∑ j, (1 + evenClassIndicator (sz c j)) := by
        apply sum_lt_sum
        · intro j _
          have h := allsmall j
          unfold evenClassIndicator
          omega
        · exact ⟨i,mem_univ _,by simp [hi',evenClassIndicator]⟩
      rw [size_sum, sum_add_distrib, hc.1.1] at hlt
      simp at hlt
      omega
    · push Not at allsmall
      obtain ⟨j,hj⟩ := allsmall
      exact move_from_large c hc hi' hj
  intro i
  change 0 < sz c i ∧ sz c i + D + deficiency G D ≤ Fintype.card V + evenClassIndicator (sz c i)
  refine ⟨positive i,?_⟩
  let S := (univ : Finset (Fin (D+1))).erase i
  have hle : (∑ j ∈ S, (1 + evenClassIndicator (sz c j))) ≤ ∑ j ∈ S, sz c j := by
    apply sum_le_sum
    intro j _
    have := positive j
    unfold evenClassIndicator
    omega
  have hbase := univ.sum_erase_add (fun j => sz c j) (mem_univ i)
  have hcount := univ.sum_erase_add (fun j => evenClassIndicator (sz c j)) (mem_univ i)
  rw [size_sum] at hbase
  rw [hc.1.1] at hcount
  have hsize : S.card = D := by simp [S]
  simp [sum_add_distrib,hsize] at hle
  dsimp [S] at hle
  omega

end Conformability
