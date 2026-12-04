import Conformability.PermittedPathPacking

/-! Arrange all the unmarked colors in order. Their consecutive pairs are
the edges of a path. A single packed bijection attaches a different crossing
path to every pair, with no conflict between consecutive pairs. -/

namespace Conformability

open SimpleGraph Finset
open scoped Classical

namespace PathChain

def consecutive (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i.val + 1 = j.val ∨ j.val + 1 = i.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by rcases h with h | h <;> omega⟩

instance (n : ℕ) : DecidableRel (consecutive n).Adj := fun _ _ =>
  inferInstanceAs (Decidable (_ ∨ _))

theorem degree_le_two {n : ℕ} (i : Fin n) : (consecutive n).degree i ≤ 2 := by
  classical
  let f (z : (consecutive n).neighborFinset i) : Bool := decide (z.val.val < i.val)
  have inj : Function.Injective f := by
    intro x y he
    have hx := ((consecutive n).mem_neighborFinset i x.val).mp x.property
    have hy := ((consecutive n).mem_neighborFinset i y.val).mp y.property
    change i.val + 1 = x.val.val ∨ x.val.val + 1 = i.val at hx
    change i.val + 1 = y.val.val ∨ y.val.val + 1 = i.val at hy
    refine Subtype.ext (Fin.ext ?_)
    have same : x.val.val < i.val ↔ y.val.val < i.val := by simpa [f] using he
    omega
  rw [← card_neighborFinset_eq_degree]
  simpa only [Fintype.card_coe, Fintype.card_bool] using Fintype.card_le_of_injective f inj

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- A forbiddance at a color excludes its incident chain edges. A path
conflict between adjacent chain edges is forbidden too. -/
theorem assign {n r s b : ℕ} (K : SimpleGraph Y) [DecidableRel K.Adj]
    (block : Fin (n+1) → Finset Y) (size : Fintype.card Y = n)
    (row : ∀ i, (block i).card ≤ r)
    (col : ∀ y, (univ.filter fun i => y ∈ block i).card ≤ s)
    (degree : ∀ y, K.degree y ≤ b) (room : 2*r + 2*s + 4*b + 2 < n) :
    ∃ assign : Fin n ≃ Y,
      (∀ i, assign i ∉ block i.castSucc ∧ assign i ∉ block i.succ) ∧
      ∀ i j, i.val + 1 = j.val → ¬ K.Adj (assign i) (assign j) := by
  classical
  let bad (i : Fin n) := block i.castSucc ∪ block i.succ
  have byRow (i : Fin n) : (bad i).card ≤ 2*r := calc
    _ ≤ (block i.castSucc).card + (block i.succ).card := card_union_le _ _
    _ ≤ _ := by have := row i.castSucc; have := row i.succ; omega
  have count (f : Fin n ↪ Fin (n+1)) (S : Finset (Fin (n+1))) :
      (univ.filter fun z => f z ∈ S).card ≤ S.card := by
    exact card_le_card_of_injOn f (fun _ hz => (mem_filter.mp hz).2)
      (fun _ _ _ _ he => f.injective he)
  have byCol (y : Y) : (univ.filter fun i => y ∈ bad i).card ≤ 2*s := by
    let S := univ.filter fun i => y ∈ block i
    let l := univ.filter fun i : Fin n => i.castSucc ∈ S
    let r' := univ.filter fun i : Fin n => i.succ ∈ S
    have eq : (univ.filter fun i => y ∈ bad i) = l ∪ r' := by
      ext i
      simp [bad, S, l, r']
    have cl : l.card ≤ S.card := count ⟨Fin.castSucc, Fin.castSucc_injective _⟩ S
    have cr : r'.card ≤ S.card := count ⟨Fin.succ, Fin.succ_injective _⟩ S
    have total := col y
    change S.card ≤ s at total
    rw [eq]
    exact (card_union_le _ _).trans (by omega)
  obtain ⟨assign, avoids, clean⟩ := pack_with_forbidden (consecutive n) K bad
    (by simpa using size.symm) 2 b (2*r) (2*s) degree_le_two degree byRow byCol
    (by simp only [Fintype.card_fin]; omega)
  refine ⟨assign, fun i => ?_, fun i j h => clean i j (Or.inl h)⟩
  simpa [bad] using avoids i

end PathChain

end Conformability
