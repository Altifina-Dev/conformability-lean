import Conformability.TwoShoreCount
import Conformability.Parity

/-! The capacity of the crossing paths in the small-deficiency two-core case. -/

namespace Conformability

open SimpleGraph Finset ShoreCount

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Every direct edge is available as a path. Among the exceptional vertices,
those outside T spend at least ℓ units of deficiency apiece. The degree
count then guarantees at least D direct edges and two-edge path slots in total. -/
theorem crossing_path_capacity {D ℓ : ℕ} (cap : ∀ v, G.degree v ≤ D)
    (order : Fintype.card V + 1 ≤ 2*D) (A B Y T : Finset V)
    (ab : Disjoint A B) (ay : Disjoint A Y) (by' : Disjoint B Y)
    (cover : A ∪ B ∪ Y = univ) (largeA : 9*D ≤ 10*A.card) (largeB : 9*D ≤ 10*B.card)
    (small : deficiency G D < D) (eligible : T ⊆ Y)
    (cost : ∀ v ∈ Y \ T, ℓ ≤ D - G.degree v)
    (scale : 2*D + 3*ℓ ≤ 2*ℓ*ℓ) :
    D ≤ links G A B + ℓ*T.card := by
  classical
  by_contra! short
  have defExact : lost G D A + lost G D B + lost G D Y = deficiency G D := by
    unfold lost deficiency
    rw [← sum_union ab, ← sum_union (disjoint_union_left.mpr ⟨ay, by'⟩), cover]
  have few : links G A B < D := by omega
  obtain ⟨_, _, count⟩ := two_shore_degree_count G cap order A B Y ab ay by' cover
    largeA largeB few (by omega) (by omega)
  have pay : (Y \ T).card * ℓ ≤ lost G D Y := calc
    _ = ∑ _v ∈ Y \ T, ℓ := by simp
    _ ≤ ∑ v ∈ Y \ T, (D - G.degree v) := sum_le_sum cost
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => Nat.zero_le _)
  have size := card_sdiff_add_card_eq_card eligible
  have reserve : Y.card * ℓ ≤ lost G D Y + ℓ*T.card := by
    calc
      _ = ((Y \ T).card + T.card) * ℓ := congrArg (· * ℓ) size.symm
      _ = (Y \ T).card * ℓ + ℓ*T.card := by ring
      _ ≤ _ := Nat.add_le_add_right pay _
  have smallY : Y.card + 3 ≤ 2*ℓ := by
    by_contra! contra
    have pos : 0 < ℓ := by
      by_contra! hh
      have hh' : ℓ = 0 := by omega
      simp [hh'] at scale
      omega
    have gap := Nat.mul_lt_mul_of_pos_right contra pos
    nlinarith only [gap, scale, reserve, short, defExact, small,
      Nat.zero_le (lost G D A), Nat.zero_le (lost G D B), Nat.zero_le (links G A B)]
  have poly := Nat.mul_le_mul_left Y.card smallY
  nlinarith only [count, defExact, small, reserve, poly, short, Nat.zero_le (links G Y Y)]

end Conformability
