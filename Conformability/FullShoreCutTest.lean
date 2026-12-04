import Conformability.TwoShoreCount

/-! The last cut count in the two-core proof. A full core has at least D
edges leaving it if its order is between one and D. When the path count
is too small, every one of these edges is counted by the path test. -/

namespace Conformability

open SimpleGraph Finset ShoreCount
open scoped Classical
open private symmetric_links incidence internal_cap from Conformability.TwoShoreCount

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem boundary_of_full_shore {D : ℕ} (A B Y : Finset V)
    (ab : Disjoint A B) (ay : Disjoint A Y) (by' : Disjoint B Y) (cover : A ∪ B ∪ Y = univ)
    (cap : ∀ v, G.degree v ≤ D) (full : ∀ v ∈ B, G.degree v = D) (pos : 0 < B.card)
    (size : B.card ≤ D) : D ≤ links G A B + links G Y B := by
  have bal := incidence G cap ab ay by' cover B
  have zero : lost G D B = 0 := sum_eq_zero fun x hx => by rw [full x hx, Nat.sub_self]
  have internal := internal_cap G B
  rw [zero, zero_add, symmetric_links G B A, symmetric_links G B Y] at bal
  have rearrange : B.card * D = B.card * (B.card-1) + D + (B.card-1)*(D-B.card) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt pos)
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le size
    rw [ht, hk]
    simp
    ring
  omega

private theorem missing_inside {D : ℕ} (Y : Finset V) (cap : ∀ v, G.degree v ≤ D)
    (clique : ∀ v w, v ≠ w → G.degree v < D → G.degree w < D → G.Adj v w) :
    Y.card*Y.card ≤ links G Y Y + Y.card + 2*Y.card*(Y.filter fun w => G.degree w = D).card := by
  let F := Y.filter fun w => G.degree w = D
  have vertex (v : V) (hv : v ∈ Y) : Y.card ≤ (G.neighborFinset v ∩ Y).card + 1 + F.card +
      (if G.degree v = D then Y.card else 0) := by
    by_cases h : G.degree v = D
    · simp [h]
    · have sub : Y ⊆ insert v ((G.neighborFinset v ∩ Y) ∪ F) := by
        intro w hw
        by_cases eq : w = v
        · exact mem_insert.mpr (.inl eq)
        by_cases f : G.degree w = D
        · exact mem_insert.mpr (.inr (mem_union_right _ (mem_filter.mpr ⟨hw, f⟩)))
        have edge := clique v w (Ne.symm eq) (lt_of_le_of_ne (cap v) h) (lt_of_le_of_ne (cap w) f)
        exact mem_insert.mpr (.inr (mem_union_left _ (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr edge,hw⟩)))
      have a := card_le_card sub
      have b := card_insert_le v ((G.neighborFinset v ∩ Y) ∪ F)
      have c := card_union_le (G.neighborFinset v ∩ Y) F
      simp only [ite_eq_right h, add_zero]
      omega
  have bound := sum_le_sum vertex
  have sumFull : (∑ v ∈ Y, if G.degree v = D then Y.card else 0) = F.card*Y.card := by
    rw [← sum_filter]
    simp [F]
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, sumFull] at bound
  unfold links
  dsimp only [F] at *
  nlinarith only [bound]

/-- Every vertex counted by the path test is allowed to supply up to ℓ
two-edge paths. When one core is full, the small exceptional set and the
clique of deficient vertices force the test to reach D. -/
theorem full_shore_cut_test {D k ℓ g : ℕ} (A B Y : Finset V)
    (cap : ∀ v, G.degree v ≤ D) (order : Fintype.card V+1 ≤ 2*D)
    (ab : Disjoint A B) (ay : Disjoint A Y) (by' : Disjoint B Y) (cover : A ∪ B ∪ Y = univ)
    (largeA : 9*D ≤ 10*A.card) (largeB : 9*D ≤ 10*B.card) (posB : 0 < B.card)
    (fullB : ∀ v ∈ B, G.degree v = D) (smallA : lost G D A ≤ D)
    (clique : ∀ v w, v ≠ w → G.degree v < D → G.degree w < D → G.Adj v w)
    (positive : 0 < k) (clip : k ≤ ℓ)
    (both : ∀ v ∈ Y, G.degree v = D →
      k ≤ (G.neighborFinset v ∩ A).card ∧ k ≤ (G.neighborFinset v ∩ B).card)
    (aSize : lost G D A = 0 ∨ k ≤ (A.filter fun w => G.degree w < D).card)
    (room : 4*Y.card+2+2*Y.card*(D/k) < min D (min k g)) :
    D ≤ links G A B + ∑ v ∈ Y, if D-G.degree v ≤ g then
      min ℓ (min (G.neighborFinset v ∩ A).card (G.neighborFinset v ∩ B).card) else 0 := by
  classical
  let count (v : V) := if D-G.degree v ≤ g then
    min ℓ (min (G.neighborFinset v ∩ A).card (G.neighborFinset v ∩ B).card) else 0
  let F := Y.filter fun w => G.degree w = D
  change D ≤ links G A B + ∑ v ∈ Y, count v
  by_contra! short
  have zero : lost G D B = 0 := sum_eq_zero fun x hx => by rw [fullB x hx, Nat.sub_self]
  obtain ⟨_, sizeB, numerical⟩ := two_shore_degree_count G cap order A B Y ab ay by' cover
    largeA largeB (by omega) smallA (by omega)
  have fullCount (v : V) (hv : v ∈ F) : k ≤ count v := by
    obtain ⟨hy, h⟩ := mem_filter.mp hv
    have both' := both v hy h
    simpa [count, h] using le_min clip (le_min both'.1 both'.2)
  have pay : F.card*k ≤ ∑ v ∈ Y, count v := calc
    _ = ∑ _v ∈ F, k := by simp
    _ ≤ ∑ v ∈ F, count v := sum_le_sum fullCount
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
  have fsize : F.card ≤ D/k := (Nat.le_div_iff_mul_le positive).mpr (by omega)
  have nonedges := missing_inside G Y cap clique
  change Y.card*Y.card ≤ links G Y Y + Y.card + 2*Y.card*F.card at nonedges
  have maxLost := Nat.mul_le_mul_left (2*Y.card) fsize
  have inequality : lost G D Y + 2*(D-links G A B) + D ≤
      lost G D A + (4*Y.card+2+2*Y.card*(D/k)) := by
    have identity : D-links G A B + links G A B = D := Nat.sub_add_cancel (by omega)
    nlinarith only [numerical, identity, zero, nonedges, maxLost]
  have many : k ≤ (A.filter fun w => G.degree w < D).card := aSize.resolve_left (by omega)
  have each (v : V) (hv : v ∈ Y) : count v = (G.neighborFinset v ∩ B).card := by
    have loss : D-G.degree v ≤ lost G D Y := single_le_sum (f := fun w => D-G.degree w)
      (fun _ _ => Nat.zero_le _) hv
    have gOK : D-G.degree v ≤ g := by omega
    have localCount : count v ≤ ∑ w ∈ Y, count w := single_le_sum (fun _ _ => Nat.zero_le _) hv
    have toA : k ≤ (G.neighborFinset v ∩ A).card := by
      by_cases full : G.degree v = D
      · exact (both v hv full).1
      apply many.trans (card_le_card ?_)
      intro w hw
      obtain ⟨ha, ld⟩ := mem_filter.mp hw
      have ne : v ≠ w := fun eq => disjoint_left.mp ay ha (eq ▸ hv)
      exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr
        (clique v w ne (lt_of_le_of_ne (cap v) full) ld), ha⟩
    have under : count v < k := by omega
    have smallB : (G.neighborFinset v ∩ B).card < k := by
      by_contra! h
      have lower := le_min clip (le_min toA h)
      exact under.not_ge (by simpa only [count, ite_eq_left gOK] using lower)
    simp only [count, ite_eq_left gOK, min_eq_right (smallB.le.trans toA),
      min_eq_right (smallB.le.trans clip)]
  have bound := boundary_of_full_shore G A B Y ab ay by' cover cap fullB posB sizeB
  have countB : (∑ v ∈ Y, count v) = links G Y B := sum_congr rfl each
  omega

end Conformability
