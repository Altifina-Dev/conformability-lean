import Conformability.OddCoreSaturation
import Conformability.SingletonElimination
import Conformability.DeficientDeletion
import Mathlib.Algebra.BigOperators.Fin

/-! Saturation supported on the only deficient vertex of an odd core in Lemma 5.2. -/

namespace Conformability

open Finset SimpleGraph
open scoped Classical
open private odd_mem from Conformability.SingletonElimination
open private even_tally opposite_tally parity_finite_labels from Conformability.OddCoreSaturation

variable {V : Type*} [Fintype V] {D : ℕ}

private abbrev cs {n : ℕ} (a : V → Fin n) (i : Fin n) :=
  (univ.filter (fun v => a v = i)).card

private theorem odd_tally {n : ℕ} (a : V → Fin n) : (parityClasses a 1).card = ∑ i, cs a i % 2 := by
  have shape : parityClasses a 1 = univ.filter (fun i => cs a i % 2 = 1) := by
    ext i
    rw [odd_mem,mem_filter]
    simp
  rw [shape,card_filter]
  apply sum_congr rfl
  intro i _
  split <;> omega

private theorem odd_mod {n : ℕ} (a : V → Fin n) :
    (parityClasses a 1).card % 2 = Fintype.card V % 2 := by
  rw [odd_tally,← sum_nat_mod]
  congr 1
  simpa [cs] using sum_card_fiberwise_eq_card_filter univ univ a

private theorem even_plus_odd (a : V → Fin (D+1)) :
    (parityClasses a 0).card + (parityClasses a 1).card = D+1 := by
  rw [even_tally,odd_tally,← sum_add_distrib]
  have localCount (i : Fin (D+1)) :
      evenClassIndicator (colorClassSize a i) + cs a i % 2 = 1 := by
    change 1 - cs a i % 2 + cs a i % 2 = 1
    omega
  simp [localCount]

private theorem odds_after_delete (a : V → Fin (D+1)) (x : V) :
    (parityClasses (fun v : Away x => a v.val) 1).card + cs a (a x) % 2 =
    (parityClasses a 1).card + cs (fun v : Away x => a v.val) (a x) % 2 := by
  classical
  let rest (v : Away x) := a v.val
  have count (i) : cs a i = cs rest i + if a x = i then 1 else 0 :=
    card_after_deleting_vertex x (fun v => a v = i)
  have other : (∑ i ∈ univ.erase (a x), cs a i % 2) =
      ∑ i ∈ univ.erase (a x), cs rest i % 2 := by
    apply sum_congr rfl
    intro i hi
    rw [count]
    simp [(mem_erase.mp hi).1.symm]
  have aSum := univ.sum_erase_add (fun i => cs a i % 2) (mem_univ (a x))
  have bSum := univ.sum_erase_add (fun i => cs rest i % 2) (mem_univ (a x))
  rw [odd_tally,odd_tally]
  change (∑ i, cs rest i % 2) + _ = (∑ i, cs a i % 2) + cs rest (a x) % 2
  omega

private theorem lift_singleton {G : SimpleGraph V} [DecidableRel G.Adj] {Y : Finset V}
    (x : V) (hx : x ∈ Y) (b : (awayGraph G x).Coloring (Fin D))
    (count : (parityClasses b 1).card + deficiency G D = D) :
    ∃ c : G.Coloring (Fin (D+1)), ExtremalSaturated Y c := by
  classical
  let paint (v : V) : Fin (D+1) := if h : v = x then Fin.last D else (b ⟨v,h⟩).castSucc
  let c : G.Coloring (Fin (D+1)) := Coloring.mk paint (by
    intro u v uv
    by_cases ux : u = x
    · subst u
      simp [paint,uv.ne.symm]
      exact (Fin.castSucc_ne_last _).symm
    by_cases vx : v = x
    · subst v; simp [paint,uv.ne]
    simpa [paint,ux,vx] using (b.valid (show (awayGraph G x).Adj ⟨u,ux⟩ ⟨v,vx⟩ from uv)))
  have atX : c x = Fin.last D := by change paint x = _; simp [paint]
  have away (v : Away x) : c v.val = (b v).castSucc := by change paint v.val = _; simp [paint,v.property]
  have last : cs c (Fin.last D) = 1 := by
    have eq : univ.filter (fun v => c v = Fin.last D) = {x} := by
      ext v
      by_cases vx : v = x
      · simp [vx,atX]
      have h := away ⟨v,vx⟩
      simp [h,vx]
    simp [cs,eq]
  have keep (i : Fin D) : cs c i.castSucc = cs b i := by
    have h := card_after_deleting_vertex x (fun v => c v = i.castSucc)
    rw [ite_eq_right_iff.mpr (by simp [atX,ne_comm])] at h
    simpa [cs,away] using h
  apply extremal_of_saturation c
  refine ⟨?_,?_⟩
  · change (∑ i, evenClassIndicator (cs c i)) = deficiency G D
    rw [Fin.sum_univ_castSucc,last]
    have sum : (∑ i, evenClassIndicator (cs b i)) + (∑ i, cs b i % 2) = D := by
      rw [← sum_add_distrib]
      have one (i : Fin D) : evenClassIndicator (cs b i) + cs b i % 2 = 1 := by
        unfold evenClassIndicator; omega
      simp [one]
    simp only [keep,evenClassIndicator, Nat.reduceMod, Nat.sub_self, Nat.add_zero] at *
    rw [odd_tally] at count
    omega
  · intro i hi
    exact ⟨x,hx,fun eq => by
      have il : i = Fin.last D := eq.symm.trans atX
      rw [il] at hi
      change cs c (Fin.last D) % 2 = 0 at hi
      rw [last] at hi
      omega⟩

/-- In the unique-deficient case, conformability of the core and its one-vertex
deletion suffice for supported saturation, as provided by admissibility in Lemma 5.2. -/
theorem extremal_saturation_sole_deficient (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : ℕ) (cap : ∀ v, G.degree v ≤ D) (odd : Odd (Fintype.card V))
    (room : D+1+deficiency G D ≤ Fintype.card V) (order : Fintype.card V + 1 ≤ 2*D)
    (x : V) (dx : G.degree x < D) (full : ∀ v, v ≠ x → G.degree v = D)
    (conf : Conformable G D) (delconf : Conformable (awayGraph G x) D)
    (Y : Finset V) (hx : x ∈ Y) : ∃ c : G.Coloring (Fin (D+1)), ExtremalSaturated Y c := by
  classical
  let H := awayGraph G x
  let d := G.degree x
  have d0 : deficiency G D + d = D := by rw [deficiency_of_sole G x full]; exact Nat.sub_add_cancel dx.le
  have dH : deficiency H D = d := away_deficiency_of_sole G x full
  have capH (v : Away x) : H.degree v ≤ D := by
    have h := away_degree G x v
    rw [full _ v.property] at h
    change (awayGraph G x).degree v ≤ D
    omega
  have card : Fintype.card (Away x) + 1 = Fintype.card V := by
    have hd := card_after_deleting_vertex x (fun _ => True)
    simpa using hd.symm
  have evenH : Fintype.card (Away x) % 2 = 0 := by
    obtain ⟨p,hp⟩ := odd
    omega
  have low := away_degenerate_of_sole G x full (by change 0 < d; omega) (by omega)
  obtain ⟨c,pc⟩ := conf
  have pc' := pc
  rw [opposite_tally odd] at pc'
  by_cases settled : (parityClasses c 0).card = deficiency G D ∧ cs c (c x) % 2 = 1
  · apply extremal_of_saturation c
    refine ⟨(even_tally c).symm.trans settled.1,?_⟩
    intro i hi
    exact ⟨x,hx,fun eq => by
      rw [← eq] at hi
      change cs c (c x) % 2 = 0 at hi
      have := settled.2
      omega⟩
  let rest : H.Coloring (Fin (D+1)) := Coloring.mk (fun v => c v.val) (fun h => c.valid h)
  have preHigh : d+2 ≤ (parityClasses rest 1).card := by
    have sums := even_plus_odd (fun v => c v)
    have after := odds_after_delete (fun v => c v) x
    have own := card_after_deleting_vertex x (fun v => c v = c x)
    simp only at own
    change cs c (c x) = cs rest (c x) + 1 at own
    change (parityClasses rest 1).card + cs c (c x) % 2 =
      (parityClasses c 1).card + cs rest (c x) % 2 at after
    change (parityClasses c 0).card + (parityClasses c 1).card = D+1 at sums
    have parity := oppositeParityCount_mod_two G cap (fun v => c v)
    rw [opposite_tally odd] at parity
    change (parityClasses c 0).card % 2 = deficiency G D % 2 at parity
    change (parityClasses c 0).card ≤ deficiency G D at pc'
    omega
  have sizeH : Fintype.card (Away x) < 2*(D+1) := by omega
  obtain ⟨high,_,enough⟩ := discard_one_color rest sizeH capH low
  obtain ⟨base,small⟩ := delconf
  have opp : oppositeParityCount (fun v => base v) = (parityClasses base 1).card := by
    apply congrArg Finset.card
    ext i
    rw [odd_mem]
    simp only [mem_filter,mem_univ,true_and]
    change cs base i % 2 ≠ Fintype.card (Away x) % 2 ↔ cs base i % 2 = 1
    omega
  have small' : (parityClasses base 1).card ≤ d := opp ▸ small.trans_eq dH
  obtain ⟨lo,less,_⟩ := discard_one_color base sizeH capH low
  have mod := oppositeParityCount_mod_two H capH (fun v => base v)
  rw [opp,dH] at mod
  have m₁ := odd_mod (fun v => base v)
  have m₂ := odd_mod (fun v => lo v)
  change (parityClasses base 1).card % 2 = _ at m₁
  change (parityClasses lo 1).card % 2 = _ at m₂
  obtain ⟨b,hb⟩ := interpolate_parity_classes H (C := Fin D) (by
    intro F ne
    obtain ⟨v,hv,hd⟩ := low F ne
    refine ⟨v,hv,?_⟩
    rw [Fintype.card_fin]
    convert! hd using 2
    exact filter_congr_decidable _ _ _) lo high 1 d (less.trans small') (by omega) (by omega)
  exact lift_singleton x hx b (by omega)

end Conformability
