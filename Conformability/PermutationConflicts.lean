import Conformability.Hall
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic

/-! Counting permutations with many forbidden images, for Lemma 3.4. -/

namespace Conformability

open Finset
open scoped Classical

variable {C I : Type*} [Fintype C]

private theorem fixed_images_bound (T : Finset C) (f : T → C) :
    (univ.filter (fun σ : Equiv.Perm C => ∀ a : T, σ a.val = f a)).card ≤
      (Fintype.card C - T.card).factorial := by
  classical
  let F := univ.filter (fun σ : Equiv.Perm C => ∀ a : T, σ a.val = f a)
  by_cases ne : F.Nonempty
  · obtain ⟨ρ,hρ⟩ := ne
    have bound : F.card ≤ (permsOfFinset Tᶜ).card := by
      apply card_le_card_of_injOn (fun σ => Equiv.trans σ ρ.symm)
      · intro σ hσ
        apply mem_perms_of_finset_iff.mpr
        intro x moved
        apply mem_compl.mpr
        intro hx
        have same := ((mem_filter.mp hσ).2 ⟨x,hx⟩).trans ((mem_filter.mp hρ).2 ⟨x,hx⟩).symm
        exact moved ((congrArg ρ.symm same).trans (ρ.symm_apply_apply x))
      · intro σ _ τ _ eq
        exact Equiv.ext (fun x => ρ.symm.injective (congrArg (fun e : Equiv.Perm C => e x) eq))
    simpa only [card_perms_of_finset,card_compl] using bound
  · change F.card ≤ _
    rw [not_nonempty_iff_eq_empty.mp ne,card_empty]
    exact Nat.zero_le _

private theorem permutation_bad_on (T : Finset C) (bad : C → Finset C) (B : ℕ)
    (bound : ∀ a, (bad a).card ≤ B) :
    (univ.filter (fun σ : Equiv.Perm C => ∀ a : T, σ a.val ∈ bad a.val)).card ≤
      B^T.card * (Fintype.card C-T.card).factorial := by
  classical
  let A := (a : T) → ↥(bad a.val)
  let fiber (f : A) := univ.filter (fun σ : Equiv.Perm C => ∀ a : T, σ a.val = (f a).val)
  have incl : (univ.filter (fun σ : Equiv.Perm C => ∀ a : T, σ a.val ∈ bad a.val)) ⊆ univ.biUnion fiber := by
    intro σ hσ
    let f : A := fun a => ⟨σ a.val,(mem_filter.mp hσ).2 a⟩
    exact mem_biUnion.mpr ⟨f,mem_univ _,mem_filter.mpr ⟨mem_univ _,fun _ => rfl⟩⟩
  have fibers (f : A) : (fiber f).card ≤ (Fintype.card C-T.card).factorial := fixed_images_bound T _
  have cardA : Fintype.card A ≤ B^T.card := calc
    _ = ∏ a : T, (bad a.val).card := by simp [A,Fintype.card_pi]
    _ ≤ ∏ _a : T, B := prod_le_prod (fun a _ => bound a.val)
    _ = _ := by simp
  calc
    _ ≤ (univ.biUnion fiber).card := card_le_card incl
    _ ≤ ∑ f, (fiber f).card := card_biUnion_le
    _ ≤ ∑ _f : A, (Fintype.card C-T.card).factorial := sum_le_sum (fun f _ => fibers f)
    _ = Fintype.card A * (Fintype.card C-T.card).factorial := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ cardA

/-- Every row uses each temporary color at most once. A common permutation leaves
fewer than `t` conflicts at every row whenever the factorial union bound holds. -/
theorem permutation_few_conflicts [Fintype I] (bad : I → C → Finset C) (B t : ℕ)
    (bound : ∀ i c, (bad i c).card ≤ B) (size : t ≤ Fintype.card C)
    (tail : Fintype.card I * B^t < t.factorial) :
    ∃ σ : Equiv.Perm C, ∀ i, (univ.filter (fun c => σ c ∈ bad i c)).card < t := by
  classical
  let r := Fintype.card C
  let targets := (univ : Finset C).powersetCard t
  let badOn (i : I) (T : Finset C) := univ.filter (fun σ : Equiv.Perm C => ∀ a : T, σ a.val ∈ bad i a.val)
  let fail (i : I) := targets.biUnion (badOn i)
  have cf (i : I) : (fail i).card ≤ r.choose t * (B^t * (r-t).factorial) := calc
    _ ≤ ∑ T ∈ targets, (badOn i T).card := card_biUnion_le
    _ ≤ ∑ _T ∈ targets, B^t * (r-t).factorial := sum_le_sum (by
      intro T hT
      simpa only [(mem_powersetCard.mp hT).2] using permutation_bad_on T (bad i) B (bound i))
    _ = _ := by simp [targets,r]
  have total : (univ.biUnion fail).card ≤ Fintype.card I * (r.choose t * (B^t * (r-t).factorial)) := calc
    _ ≤ ∑ i, (fail i).card := card_biUnion_le
    _ ≤ ∑ _i : I, r.choose t * (B^t * (r-t).factorial) := sum_le_sum (fun i _ => cf i)
    _ = _ := by simp
  have pos : 0 < r.choose t * (r-t).factorial := Nat.mul_pos (Nat.choose_pos size) (Nat.factorial_pos _)
  have small : (univ.biUnion fail).card < (univ : Finset (Equiv.Perm C)).card := calc
    _ ≤ _ := total
    _ = (Fintype.card I * B^t) * (r.choose t * (r-t).factorial) := by ac_rfl
    _ < t.factorial * (r.choose t * (r-t).factorial) := Nat.mul_lt_mul_of_pos_right tail pos
    _ = _ := by rw [card_univ,Fintype.card_perm,← Nat.choose_mul_factorial_mul_factorial size]; ac_rfl
  obtain ⟨σ,_,good⟩ := exists_mem_notMem_of_card_lt_card small
  refine ⟨σ,fun i => ?_⟩
  by_contra! h
  obtain ⟨T,sub,card⟩ := exists_subset_card_eq h
  apply good
  refine mem_biUnion.mpr ⟨i,mem_univ _,mem_biUnion.mpr ⟨T,mem_powersetCard.mpr ⟨subset_univ _,card⟩,?_⟩⟩
  exact mem_filter.mpr ⟨mem_univ _,fun a => (mem_filter.mp (sub a.property)).2⟩

end Conformability
