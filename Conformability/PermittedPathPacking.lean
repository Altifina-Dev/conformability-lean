import Conformability.ForbiddenLabels

/-! Assigning paths to the edges of a prescribed color tree. A swap avoids both
the forbidden labels and intersections between paths assigned to incident edges. -/

namespace Conformability

open SimpleGraph Finset
open scoped Classical

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

/-- A list version of the elementary graph-packing exchange. The term a
also excludes swapping a vertex with one of its neighbors. -/
theorem pack_with_forbidden (H : SimpleGraph X) [DecidableRel H.Adj]
    (K : SimpleGraph Y) [DecidableRel K.Adj] (forbid : X → Finset Y)
    (size : Fintype.card X = Fintype.card Y) (a b r s : ℕ)
    (hdeg : ∀ x, H.degree x ≤ a) (kdeg : ∀ y, K.degree y ≤ b)
    (row : ∀ x, (forbid x).card ≤ r)
    (col : ∀ y, (univ.filter fun x => y ∈ forbid x).card ≤ s)
    (space : r + s + 2*(a*b) + a < Fintype.card X) :
    ∃ p : X ≃ Y, (∀ x, p x ∉ forbid x) ∧ ∀ x z, H.Adj x z → ¬ K.Adj (p x) (p z) := by
  classical
  let bad (p : X ≃ Y) := univ.filter fun x => p x ∈ forbid x ∨ ∃ z, H.Adj x z ∧ K.Adj (p x) (p z)
  have mem_bad (p : X ≃ Y) (x : X) : x ∈ bad p ↔ p x ∈ forbid x ∨
      ∃ z, H.Adj x z ∧ K.Adj (p x) (p z) := by simp [bad]
  let attainable (n : ℕ) := ∃ p : X ≃ Y, (bad p).card = n
  have exists_min : ∃ n, attainable n := ⟨_, Fintype.equivOfCardEq size, rfl⟩
  obtain ⟨p, hp⟩ := Nat.find_spec exists_min
  have minimal (q : X ≃ Y) : (bad p).card ≤ (bad q).card :=
    hp ▸ Nat.find_min' exists_min (show attainable (bad q).card from ⟨q, rfl⟩)
  have clean (x : X) : x ∉ bad p := by
    intro hx
    let pre (S : Finset Y) := S.map p.symm.toEmbedding
    have inpre (S : Finset Y) (z : X) : z ∈ pre S ↔ p z ∈ S := by simp [pre]
    let R := pre (forbid x)
    let S := univ.filter fun z => p x ∈ forbid z
    let N := H.neighborFinset x
    let U := N.biUnion fun z => pre (K.neighborFinset (p z))
    let W := (pre (K.neighborFinset (p x))).biUnion (fun z => H.neighborFinset z)
    have cr : R.card ≤ r := by simpa [R, pre] using row x
    have cs : S.card ≤ s := col _
    have cn : N.card ≤ a := (H.card_neighborFinset_eq_degree x).le.trans (hdeg x)
    have cu : U.card ≤ a*b := (card_biUnion_le_card_mul N _ b (fun z _ => by
      simpa [pre] using kdeg (p z))).trans (Nat.mul_le_mul_right b cn)
    have cw : W.card ≤ a*b := by
      have count : (pre (K.neighborFinset (p x))).card ≤ b := by simpa [pre] using kdeg (p x)
      exact (card_biUnion_le_card_mul _ _ a (fun z _ => by simpa using hdeg z)).trans
        (by simpa [Nat.mul_comm] using Nat.mul_le_mul_right a count)
    let avoid := (R ∪ S) ∪ (U ∪ W) ∪ N
    have small : avoid.card < (univ : Finset X).card := by
      have c₁ := card_union_le R S
      have c₂ := card_union_le U W
      have c₃ := card_union_le (R ∪ S) (U ∪ W)
      have c₄ := card_union_le ((R ∪ S) ∪ (U ∪ W)) N
      dsimp [avoid]
      omega
    obtain ⟨y, _, clear⟩ := exists_mem_notMem_of_card_lt_card small
    simp only [avoid, mem_union, not_or] at clear
    have allowedX : p y ∉ forbid x := fun h => clear.1.1.1 ((inpre _ _).mpr h)
    have allowedY : p x ∉ forbid y := fun h => clear.1.1.2 (mem_filter.mpr ⟨mem_univ _, h⟩)
    have apart : ¬ H.Adj x y := fun h => clear.2 ((H.mem_neighborFinset _ _).mpr h)
    have atX (z : X) (h : H.Adj x z) : ¬ K.Adj (p y) (p z) := fun conflict =>
      clear.1.2.1 (mem_biUnion.mpr ⟨z, (H.mem_neighborFinset _ _).mpr h,
        (inpre _ _).mpr ((K.mem_neighborFinset _ _).mpr conflict.symm)⟩)
    have atY (z : X) (h : H.Adj y z) : ¬ K.Adj (p x) (p z) := fun conflict =>
      clear.1.2.2 (mem_biUnion.mpr ⟨z, (inpre _ _).mpr ((K.mem_neighborFinset _ _).mpr conflict),
        (H.mem_neighborFinset _ _).mpr h.symm⟩)
    let q := (Equiv.swap x y).trans p
    have qx : q x = p y := by simp [q]
    have qy : q y = p x := by simp [q]
    have unchanged (z : X) (h : z ≠ x) (h' : z ≠ y) : q z = p z := by
      simp [q, Equiv.swap_apply_of_ne_of_ne h h']
    have safeX (z : X) (edge : H.Adj x z) : ¬ K.Adj (q x) (q z) := by
      rw [qx, unchanged z edge.ne.symm (fun e => apart (e ▸ edge))]
      exact atX z edge
    have safeY (z : X) (edge : H.Adj y z) : ¬ K.Adj (q y) (q z) := by
      rw [qy, unchanged z (fun e => apart (e ▸ edge.symm)) edge.ne.symm]
      exact atY z edge
    have goodX : x ∉ bad q := fun h =>
      ((mem_bad q x).mp h).elim (qx ▸ allowedX) (fun ⟨z, hz, hk⟩ => safeX z hz hk)
    have goodY : y ∉ bad q := fun h =>
      ((mem_bad q y).mp h).elim (qy ▸ allowedY) (fun ⟨z, hz, hk⟩ => safeY z hz hk)
    have sub : bad q ⊆ bad p := by
      intro v hv
      have vx : v ≠ x := fun h => goodX (h ▸ hv)
      have vy : v ≠ y := fun h => goodY (h ▸ hv)
      apply (mem_bad p v).mpr
      rcases (mem_bad q v).mp hv with h | ⟨w, hw, hq⟩
      · exact Or.inl (unchanged v vx vy ▸ h)
      · have wx : w ≠ x := fun eq => safeX v (eq ▸ hw.symm) (eq ▸ hq.symm)
        have wy : w ≠ y := fun eq => safeY v (eq ▸ hw.symm) (eq ▸ hq.symm)
        exact Or.inr ⟨w, hw, by rwa [unchanged v vx vy, unchanged w wx wy] at hq⟩
    exact (minimal q).not_gt (card_lt_card ((ssubset_iff_of_subset sub).mpr ⟨x,hx,goodX⟩))
  exact ⟨p, fun x h => clean x ((mem_bad _ _).mpr (.inl h)),
    fun x z h hk => clean x ((mem_bad _ _).mpr (.inr ⟨z,h,hk⟩))⟩

end Conformability
