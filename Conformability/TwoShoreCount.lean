import Conformability.SparseNeighborhoods

/-! The two-large-sets degree count used by the separator proof of §3 and the path count in §4. -/

open SimpleGraph Finset
open scoped Classical

namespace Conformability.ShoreCount

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def links (A B : Finset V) : ℕ := ∑ x ∈ A, (G.neighborFinset x ∩ B).card
def lost (D : ℕ) (A : Finset V) : ℕ := ∑ x ∈ A, (D-G.degree x)

open private transpose_count from Conformability.SparseNeighborhoods

private theorem symmetric_links (A B : Finset V) : links G A B = links G B A := transpose_count G A B

private theorem internal_cap (A : Finset V) :
    links G A A ≤ A.card*(A.card-1) := by
  have h (x : V) (hx : x ∈ A) : (G.neighborFinset x ∩ A).card ≤ A.card-1 := by
    rw [← card_erase_of_mem hx]
    apply card_le_card
    intro z hz
    exact mem_erase.mpr ⟨((G.mem_neighborFinset x z).mp (mem_inter.mp hz).1).ne.symm,
      (mem_inter.mp hz).2⟩
  simpa [links] using sum_le_sum h

private theorem links_cap (A B : Finset V) : links G A B ≤ A.card * B.card := by
  have h (x : V) (_ : x ∈ A) : (G.neighborFinset x ∩ B).card ≤ B.card :=
    card_le_card inter_subset_right
  simpa [links] using sum_le_sum h

private theorem incidence {D : ℕ} (cap : ∀ x, G.degree x ≤ D)
    {A B Y : Finset V} (ab : Disjoint A B) (ay : Disjoint A Y) (by' : Disjoint B Y)
    (cover : A ∪ B ∪ Y = univ) (S : Finset V) :
    lost G D S + links G S A + links G S B + links G S Y = S.card * D := by
  have d (x : V) : (G.neighborFinset x ∩ A).card + (G.neighborFinset x ∩ B).card +
      (G.neighborFinset x ∩ Y).card = G.degree x := by
    let N := G.neighborFinset x
    have dis (C C' : Finset V) (e : Disjoint C C') : Disjoint (N ∩ C) (N ∩ C') :=
      e.mono inter_subset_right inter_subset_right
    have e₁ := card_union_of_disjoint (dis A B ab)
    have e₂ := card_union_of_disjoint (dis (A ∪ B) Y (disjoint_union_left.mpr ⟨ay, by'⟩))
    rw [← e₁, ← inter_union_distrib_left, ← e₂, ← inter_union_distrib_left, cover, inter_univ]
    exact G.card_neighborFinset_eq_degree x
  unfold lost links
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  calc
    _ = ∑ _x ∈ S, D := sum_congr rfl fun x _ => by have := d x; have := cap x; omega
    _ = _ := by simp

private theorem small_side {D n A B Y e δ : ℕ}
    (hn : n+1 ≤ 2*D) (partition : A+B+Y=n) (large : 9*D ≤ 10*B) (small : e < D)
    (budget : δ ≤ D) (degree : B*D ≤ δ + e + B*(B-1) + B*Y) : A ≤ D := by
  by_contra! h
  have pos : 1 ≤ B := by omega
  have gap : B-1+Y+3 ≤ D := by omega
  have h' := Nat.mul_le_mul_left B gap
  nlinarith only [h', degree, budget, small, large]

/-- The final term links(Y,Y) counts every edge within Y twice. -/
theorem two_shore_degree_count {D : ℕ} (cap : ∀ x, G.degree x ≤ D)
    (order : Fintype.card V + 1 ≤ 2*D) (A B Y : Finset V)
    (ab : Disjoint A B) (ay : Disjoint A Y) (by' : Disjoint B Y) (cover : A ∪ B ∪ Y = univ)
    (aLarge : 9*D ≤ 10*A.card) (bLarge : 9*D ≤ 10*B.card)
    (few : links G A B < D) (da : lost G D A ≤ D) (db : lost G D B ≤ D) :
    A.card ≤ D ∧ B.card ≤ D ∧
      3*D + lost G D Y + links G Y Y ≤
      2*links G A B + lost G D A + lost G D B + (Y.card+2)*(Y.card+1) := by
  have size := congrArg Finset.card cover
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨ay,by'⟩), card_union_of_disjoint ab,
    card_univ] at size
  have ba := symmetric_links G B A
  have ya := symmetric_links G Y A
  have yb := symmetric_links G Y B
  have iA := incidence G cap ab ay by' cover A
  have iB := incidence G cap ab ay by' cover B
  have iY := incidence G cap ab ay by' cover Y
  rw [ba] at iB
  rw [ya, yb] at iY
  have hA := internal_cap G A
  have hB := internal_cap G B
  have asmall : A.card ≤ D := small_side order size bLarge few db (by linarith [links_cap G B Y])
  have bsmall : B.card ≤ D := small_side order (by omega : B.card+A.card+Y.card = Fintype.card V)
    aLarge few da (by linarith [links_cap G A Y])
  refine ⟨asmall,bsmall,?_⟩
  have apos : 0 < A.card := by omega
  have bpos : 0 < B.card := by omega
  zify [show 1 ≤ A.card by omega, show 1 ≤ B.card by omega] at *
  let a := (D : ℤ)+1-A.card
  let b := (D : ℤ)+1-B.card
  have ha : 1 ≤ a := by dsimp [a]; omega
  have hb : 1 ≤ b := by dsimp [b]; omega
  have sum : (Y.card : ℤ)+2 ≤ a+b-1 := by dsimp [a,b]; omega
  have range : a+b-1 + (Y.card+2) ≤ (D : ℤ)+1 := by dsimp [a,b]; omega
  have concave := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)
  have increasing := mul_nonneg (sub_nonneg.mpr sum) (sub_nonneg.mpr range)
  dsimp [a,b] at concave increasing
  nlinarith only [concave, increasing, hA, hB, iA, iB, iY]

end Conformability.ShoreCount
