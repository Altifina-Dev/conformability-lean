import Conformability.DeficientDeletion
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! Recognizing the excluded small degree-two core in Lemma 5.3. -/

namespace Conformability

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V]

private theorem all_other_full (G : SimpleGraph V) [DecidableRel G.Adj] {D : ℕ} (x : V)
    (dx : G.degree x = 2) (cap : ∀ v, G.degree v ≤ D) (budget : deficiency G D+2 ≤ D) :
    ∀ v, v ≠ x → G.degree v = D := by
  classical
  let cost (v : V) := D-G.degree v
  have total : ∑ v, cost v = deficiency G D := rfl
  have part := univ.sum_erase_add cost (mem_univ x)
  rw [total] at part
  have val : cost x = D-2 := by simp [cost,dx]
  intro v vx
  have spent : cost v ≤ ∑ w ∈ univ.erase x,cost w :=
    single_le_sum (f := cost) (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨vx,mem_univ _⟩)
  have cv : cost v = D-G.degree v := rfl
  have := cap x
  have := cap v
  omega

private theorem degree_two_subdivision (G : SimpleGraph V) [DecidableRel G.Adj] {D : ℕ} (x y z : V)
    (different : y ≠ z) (neigh : G.neighborFinset x = {y,z}) (order : Fintype.card V = D+2)
    (full : ∀ v, v ≠ x → G.degree v = D) :
    ∃ a b : Fin (D+1), a ≠ b ∧ Occurs (subdividedClique a b) G := by
  classical
  have xy : G.Adj x y := (G.mem_neighborFinset x y).mp (neigh ▸ mem_insert_self _ _)
  have xz : G.Adj x z := (G.mem_neighborFinset x z).mp (neigh ▸ mem_insert_of_mem (mem_singleton_self _))
  let X := Away x
  let y' : X := ⟨y,xy.ne.symm⟩
  let z' : X := ⟨z,xz.ne.symm⟩
  have size : Fintype.card X = D+1 := by
    have h := Fintype.card_congr (Equiv.optionSubtypeNe x)
    rw [Fintype.card_option] at h
    change Fintype.card X+1 = _ at h
    omega
  have universal (u : X) (uy : u ≠ y') (uz : u ≠ z') : (awayGraph G x).IsUniversal u := by
    have none : ¬G.Adj u.val x := by
      intro h
      have mem := (G.mem_neighborFinset x u.val).mpr h.symm
      rw [neigh,mem_insert,mem_singleton] at mem
      exact mem.elim (fun eq => uy (Subtype.ext eq)) (fun eq => uz (Subtype.ext eq))
    have d := away_degree G x u
    rw [full _ u.property,ite_eq_right none,Nat.add_zero] at d
    apply ((awayGraph G x).degree_eq_card_sub_one u).mp
    change _ = Fintype.card X-1
    omega
  let e : Fin (D+1) ≃ X := Fintype.equivOfCardEq (by simpa only [Fintype.card_fin] using size.symm)
  let a := e.symm y'
  let b := e.symm z'
  let f := e.optionCongr.trans (Equiv.optionSubtypeNe x)
  have ab : a ≠ b := fun eq => different (congrArg Subtype.val (e.symm.injective eq))
  refine ⟨a,b,ab,f.toEmbedding,?_⟩
  rintro (_ | u) (_ | v) h
  · exact h.elim
  · change G.Adj x (e v).val
    rcases h with ha | hb
    · simpa [ha,a,y'] using xy
    · simpa [hb,b,z'] using xz
  · change G.Adj (e u).val x
    rcases h with ha | hb
    · simpa [ha,a,y'] using xy.symm
    · simpa [hb,b,z'] using xz.symm
  · change G.Adj (e u).val (e v).val
    have uv := h.1
    have forbidden := h.2
    have outside : (u ≠ a ∧ u ≠ b) ∨ (v ≠ a ∧ v ≠ b) := by
      by_cases ua : u = a
      · exact .inr ⟨fun va => uv (ua.trans va.symm),fun vb => forbidden (.inl ⟨ua,vb⟩)⟩
      by_cases ub : u = b
      · exact .inr ⟨fun va => forbidden (.inr ⟨ub,va⟩),fun vb => uv (ub.trans vb.symm)⟩
      exact .inl ⟨ua,ub⟩
    have clean (s : Fin (D+1)) (h : s ≠ a ∧ s ≠ b) : (awayGraph G x).IsUniversal (e s) :=
      universal _ (fun eq => h.1 (e.eq_symm_apply.mpr eq)) (fun eq => h.2 (e.eq_symm_apply.mpr eq))
    cases outside with
    | inl ha => exact clean u ha (e.injective.ne uv)
    | inr hb => exact (clean v hb (e.injective.ne uv.symm)).symm

/-- A degree-two vertex in the admissible order range of the last assertion of
Lemma 5.3 is unique among deficient vertices, and the core has order Δ+4. -/
theorem degree_two_core_order (G : SimpleGraph V) [DecidableRel G.Adj] {D : ℕ} (x : V)
    (dx : G.degree x = 2) (even : Even (Fintype.card V)) (large : D+1 ≤ Fintype.card V)
    (cap : ∀ v, G.degree v ≤ D) (budget : deficiency G D+2 ≤ D)
    (room : Fintype.card V+deficiency G D ≤ 2*(D+1))
    (excluded : Even D → ∀ a b : Fin (D+1), a ≠ b → ¬ Occurs (subdividedClique a b) G) :
    Fintype.card V = D+4 ∧ deficiency G D = D-2 ∧ ∀ v, v ≠ x → G.degree v = D := by
  classical
  have full := all_other_full G x dx cap budget
  have mass := deficiency_of_sole G x full
  rw [dx] at mass
  have parity := deficiency_add_sum_degrees G cap
  rw [G.sum_degrees_eq_twice_card_edges,mass] at parity
  obtain ⟨k,hk⟩ := even
  have twice : Fintype.card V*D = k*D+k*D := by rw [hk,add_mul]
  have d2 := cap x
  have dEven : Even D := Nat.even_iff.mpr (by omega)
  have point : Fintype.card V ≠ D+2 := by
    intro eq
    obtain ⟨y,z,ne,neigh⟩ := card_eq_two.mp ((G.card_neighborFinset_eq_degree x).trans dx)
    obtain ⟨a,b,ab,occ⟩ := degree_two_subdivision G x y z ne neigh eq full
    exact excluded dEven a b ab occ
  have modtwo := Nat.even_iff.mp dEven
  exact ⟨by omega,mass,full⟩

end Conformability
