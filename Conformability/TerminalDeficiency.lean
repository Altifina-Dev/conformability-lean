import Conformability.TerminalFreeClasses
import Conformability.TerminalShoreCount

namespace Conformability
open SimpleGraph Finset
open scoped Classical
open private cls sz from Conformability.SeparatorSwap
open private neighbor_mass from Conformability.TerminalShoreCount

/-- Opposite free singletons bound the total deficiency. In particular it is
bounded independently of graph order whenever the deleted color class is
linear-sized and the separator is bounded. -/
theorem deficiency_of_opposite_shore_singletons {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {D : ℕ} {Y F : Finset V} (c : G.Coloring (Fin (D+1)))
    (hc : ExtremalSaturated Y c) (sub : F ⊆ Y) (few : F.card ≤ 2)
    (support : ∀ l, sz c l % 2 = 0 → ∃ y ∈ F, c y ≠ l)
    (i : Fin (D+1)) (large : 5 ≤ sz c i) (A B S : Finset V)
    (dis : Disjoint A B) (cover : A ∪ B = (cls c i ∪ S)ᶜ)
    (anti : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b)
    {x z : V} (xa : x ∈ A) (zb : z ∈ B) (sx : sz c (c x)=1) (sz' : sz c (c z)=1)
    (safe : ∀ v ∈ F ∪ S, c v ≠ c x ∧ c v ≠ c z)
    (cap : ∀ v, G.degree v ≤ D) (room : D+1+deficiency G D ≤ Fintype.card V) :
    sz c i % 2 = 1 ∧ (sz c i-1)*deficiency G D ≤ D+(sz c i-1)*(2*S.card+6) := by
  classical
  have xf : x ∉ F := fun hv => (safe x (mem_union_left _ hv)).1 rfl
  have zf : z ∉ F := fun hv => (safe z (mem_union_left _ hv)).2 rfl
  have xz : x ≠ z := fun e => Finset.disjoint_left.mp dis xa (e ▸ zb)
  refine ⟨large_odd_of_free_singletons c hc sub support xz
    (anti x xa z zb) xf zf sx sz' (by omega),?_⟩
  let L : Finset (Fin (D+1)) := (insert i ((F ∪ S).image (fun v => c v)))ᶜ
  let H := univ.filter (fun v => sz c i ≤ (classNeighbors c v i).card+1)
  let N := sz c i
  have banned : Lᶜ.card ≤ S.card+3 := by
    have e := card_insert_le i ((F ∪ S).image (fun v => c v))
    have f := card_image_le (s := F ∪ S) (f := fun v => c v)
    have t := card_union_le F S
    simp only [L,compl_compl]
    omega
  have supply (l : Fin (D+1)) (hl : l ∈ L) :
      1+evenClassIndicator (sz c l) ≤ (H.filter (fun v => c v=l)).card := by
    have out := mem_compl.mp hl
    have li : l ≠ i := fun e => out (mem_insert.mpr (Or.inl e))
    have no (v : V) (vl : c v=l) : v ∉ F ∪ S := fun vs => out
      (mem_insert_of_mem (mem_image.mpr ⟨v,vs,vl⟩))
    have ab : cls c l ⊆ A ∪ B := by
      intro v vc
      have cv := (mem_filter.mp vc).2
      rw [cover]
      exact mem_compl.mpr (fun h => (mem_union.mp h).elim
        (fun vi => li (cv.symm.trans (mem_filter.mp vi).2)) (fun vs => no v cv (mem_union_right _ vs)))
    have free : Disjoint (cls c l) F := Finset.disjoint_left.mpr
      (fun v vl vf => no v (mem_filter.mp vl).2 (mem_union_left _ vf))
    obtain ⟨_,bound⟩ := terminal_free_class_supply c hc sub support i l large li
      (extremal_class_sizes Y c hc room l).1 A B dis anti ab free xa zb xf zf sx sz'
    have eq : H.filter (fun v => c v=l) =
        (cls c l).filter (fun v => sz c i ≤ (classNeighbors c v i).card+1) := by
      ext v
      simp [H,cls,and_comm]
    rwa [eq]
  have mass := sum_le_sum supply
  rw [sum_add_distrib,sum_card_fiberwise_eq_card_filter] at mass
  simp only [sum_const,Nat.nsmul_eq_mul,mul_one] at mass
  have m := card_le_card (filter_subset (fun v => c v ∈ L) H)
  have parity : (∑ l ∈ L, evenClassIndicator (sz c l))+
      (∑ l ∈ Lᶜ, evenClassIndicator (sz c l)) = deficiency G D :=
    (sum_add_sum_compl _ _).trans hc.1.1
  have lost : (∑ l ∈ Lᶜ, evenClassIndicator (sz c l)) ≤ Lᶜ.card := by
    simpa using sum_le_sum (s := Lᶜ) (fun l _ =>
      (show evenClassIndicator (sz c l) ≤ 1 by unfold evenClassIndicator;omega))
  have lc := card_add_card_compl L
  simp only [Fintype.card_fin] at lc
  have many : D+deficiency G D ≤ H.card+(2*S.card+6) := by omega
  have hit : H.card*(N-1) ≤ ∑ v ∈ H, (classNeighbors c v i).card := by
    simpa using sum_le_sum (s := H) (fun v hv => (show N-1 ≤ (classNeighbors c v i).card by
      have p := (mem_filter.mp hv).2
      change N ≤ _+1 at p
      omega))
  have eq := hit.trans ((sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _).trans (neighbor_mass c i cap))
  have cost := Nat.mul_le_mul_right (N-1) many
  have pred : N-1+1=N := by change 5≤N at large;omega
  change _ ≤ N*D at eq
  change (N-1)*_ ≤ D+(N-1)*_
  nlinarith
end Conformability
