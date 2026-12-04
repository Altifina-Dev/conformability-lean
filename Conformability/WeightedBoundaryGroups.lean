import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Pairwise
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Conformability.BoundaryGroups

variable {V : Type*}

def load (d : V → ℕ) (g : List V) : ℕ := (g.map d).sum

/-- A packet consists of a group that fits and the next vertex that would
overflow it. These form two separate groups. The final group can be shorter. -/
inductive Packing (d : V → ℕ) (s : ℕ) : List V → Type _
  | last (g : List V) (fits : load d g ≤ s) : Packing d s g
  | step (g : List V) (x : V) {t : List V} (fits : load d g ≤ s) (one : d x ≤ s)
      (full : s < load d g + d x) (rest : Packing d s t) : Packing d s (g ++ x :: t)

def Packing.groups {d : V → ℕ} {s : ℕ} {xs : List V} (p : Packing d s xs) : List (List V) :=
  match p with
  | .last g _ => [g]
  | .step g x _ _ _ rest => g :: [x] :: rest.groups

theorem pack (d : V → ℕ) (s : ℕ) (xs : List V) (fits : ∀ x ∈ xs, d x ≤ s) :
    Nonempty (Packing d s xs) := by
  suffices aux : ∀ a : List V, load d a ≤ s → Nonempty (Packing d s (a ++ xs)) by
    simpa using aux [] (by simp [load])
  induction xs with
  | nil => exact fun a h => ⟨by simpa using Packing.last a h⟩
  | cons x t ih =>
    intro a ha
    have hx := fits x (by simp)
    have ht (y : V) (hy : y ∈ t) := fits y (by simp [hy])
    by_cases keep : load d a + d x ≤ s
    · simpa using ih ht (a ++ [x]) (by simpa [load] using keep)
    · obtain ⟨p⟩ := ih ht [] (by simp [load])
      exact ⟨.step a x ha hx (by omega) (by simpa using p)⟩

theorem Packing.flatten_groups {d : V → ℕ} {s : ℕ} {xs : List V} (p : Packing d s xs) :
    p.groups.flatten = xs := by
  induction p with
  | last => simp [groups]
  | step _ _ _ _ _ _ ih => simp [groups,ih]

theorem Packing.group_fits {d : V → ℕ} {s : ℕ} {xs : List V} (p : Packing d s xs) :
    ∀ g ∈ p.groups, load d g ≤ s := by
  induction p with
  | last _ fits => simpa [groups] using fits
  | step g x fits hx _ rest ih => simpa [groups,load] using And.intro fits (And.intro hx ih)

def mass (d : V → ℕ) (w : V → ℝ) (g : List V) : ℝ := (g.map (fun x => (d x : ℝ)*w x)).sum

private theorem mass_lower (d : V → ℕ) (w : V → ℝ) (g : List V) (a : ℝ)
    (bound : ∀ x ∈ g, a ≤ w x) : (load d g : ℝ)*a ≤ mass d w g := by
  induction g with
  | nil => simp [load,mass]
  | cons x t ih =>
    have h := ih (fun y hy => bound y (by simp [hy]))
    have hx := mul_le_mul_of_nonneg_left (bound x (by simp)) (Nat.cast_nonneg (d x))
    simp only [load,mass,List.map_cons,List.sum_cons,Nat.cast_add,add_mul] at h ⊢
    linarith

private theorem at_most_one (w : V → ℝ) (B : ℝ) (hB : 0 ≤ B) (g : List V)
    (bound : ∀ x ∈ g, w x ≤ B) (one : g.length ≤ 1) : (g.map w).sum ≤ B := by
  cases g with
  | nil => simpa using hB
  | cons x t =>
    have ht : t = [] := List.length_eq_zero_iff.mp (by simpa using one)
    subst t
    simpa using bound x (by simp)

/-- In decreasing weight order, each completed packet pays for the next
two representatives. The bound holds for every selection meeting each
group at most once. -/
theorem Packing.weight_bound {d : V → ℕ} {s : ℕ} {xs : List V} (p : Packing d s xs)
    (w : V → ℝ) (nonneg : ∀ x, 0 ≤ w x) (hs : 0 < s) (T : V → Bool)
    (sorted : xs.Pairwise (fun a b => w b ≤ w a)) (B : ℝ) (hB : 0 ≤ B)
    (bound : ∀ x ∈ xs, w x ≤ B) (one : ∀ g ∈ p.groups, (g.filter T).length ≤ 1) :
    (s : ℝ)*((xs.filter T).map w).sum ≤ 2*s*B + 2*mass d w xs := by
  have sp : 0 < (s : ℝ) := by exact_mod_cast hs
  induction p generalizing B with
  | last g _ =>
    have h := at_most_one w B hB (g.filter T) (fun x hx => bound x (List.mem_filter.mp hx).1)
      (one g (by simp [groups]))
    have pos := mass_lower d w g 0 (fun x _ => nonneg x)
    simp only [mul_zero] at pos
    nlinarith [mul_le_mul_of_nonneg_left h sp.le,mul_nonneg sp.le hB]
  | step g x fit single full p ih =>
    rename_i t
    let m := mass d w g + (d x : ℝ)*w x
    have boundsG (a : V) (ha : a ∈ g) := bound a (List.mem_append_left _ ha)
    have first := at_most_one w B hB (g.filter T)
      (fun a ha => boundsG a (List.mem_filter.mp ha).1) (one g (by simp [groups]))
    have atX := bound x (List.mem_append_right _ (by simp))
    have mg := mass_lower d w g 0 (fun a _ => nonneg a)
    have mp : 0 ≤ m := add_nonneg (by simpa only [mul_zero] using mg)
      (mul_nonneg (Nat.cast_nonneg _) (nonneg x))
    obtain ⟨_,xt,cross⟩ := List.pairwise_append.mp sorted
    obtain ⟨below,ord⟩ := List.pairwise_cons.mp xt
    have next (z : V) (hz : z ∈ t) : w z ≤ m/s := by
      apply (le_div_iff₀ sp).mpr
      have gsum := mass_lower d w g (w z) (fun a ha => cross a ha z (by simp [hz]))
      have xsum := mul_le_mul_of_nonneg_left (below z hz) (Nat.cast_nonneg (d x))
      have hcap : (s : ℝ) ≤ load d g + (d x : ℝ) := by exact_mod_cast full.le
      dsimp [m]
      nlinarith [mul_le_mul_of_nonneg_right hcap (nonneg z)]
    have tail := ih ord (m/s) (div_nonneg mp sp.le) next (fun a ha => one a (by simp [groups,ha]))
    have cancel : 2*(s : ℝ)*(m/s) = 2*m := by field_simp
    rw [cancel] at tail
    have curr := mul_le_mul_of_nonneg_left first sp.le
    have currX := mul_le_mul_of_nonneg_left atX sp.le
    dsimp [m,mass] at tail
    cases hx : T x <;> simp [hx,mass] <;> nlinarith [mul_nonneg sp.le hB]

end Conformability.BoundaryGroups
