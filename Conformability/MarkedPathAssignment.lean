import Conformability.UnmarkedPathChain
import Conformability.Hall

/-! Label all crossing paths. Unmarked colors form a chain, and each
marked color is attached to a different permissible chain vertex. -/

namespace Conformability.PathChain

open Finset SimpleGraph
open scoped Classical

variable {M Y : Type*} [Fintype M] [Fintype Y] [DecidableEq Y]

/-- Every path for a marked color is already chosen. The sets `hit m` describe
the unmarked paths it meets. The relation K records intersections of unmarked
paths. A vertex-color ban and a geometric intersection have separate bounds. -/
theorem assign_with_marked {n q r s b : ℕ} (K : SimpleGraph Y) [DecidableRel K.Adj]
    (forbid : Fin (n+1) → Finset Y) (banMarked : M → Finset (Fin (n+1))) (hit : M → Finset Y)
    (palette : q = n + 1 + Fintype.card M) (size : Fintype.card Y = n) (large : 100 ≤ q)
    (marked : 100*Fintype.card M ≤ q) (pathBound : 100*b ≤ q)
    (colorBound : 6*r ≤ q) (labelBound : 100*s ≤ q)
    (badColor : ∀ i, (forbid i).card ≤ r)
    (badPath : ∀ y, (univ.filter fun i => y ∈ forbid i).card ≤ s)
    (badMarked : ∀ m, (banMarked m).card ≤ s)
    (degree : ∀ y, K.degree y ≤ b) (markedHits : ∀ m, (hit m).card ≤ b)
    (unmarkedHits : ∀ y, (univ.filter fun m => y ∈ hit m).card ≤ b) :
    ∃ (parent : M ↪ Fin (n+1)) (p : Fin n ≃ Y),
      (∀ m, parent m ∉ banMarked m) ∧
      (∀ i, p i ∉ forbid i.castSucc ∧ p i ∉ forbid i.succ) ∧
      (∀ i j, i.val + 1 = j.val → ¬ K.Adj (p i) (p j)) ∧
      ∀ m i, parent m = i.castSucc ∨ parent m = i.succ → p i ∉ hit m := by
  classical
  let allows (m : M) := (banMarked m)ᶜ
  have hall (S : Finset M) : S.card ≤ (S.biUnion allows).card := by
    rcases S.eq_empty_or_nonempty with h | ⟨m, hm⟩
    · simp [h]
    · have hrow : (allows m).card = n+1-(banMarked m).card := by
        rw [show allows m = (banMarked m)ᶜ from rfl, card_compl, Fintype.card_fin]
      have := badMarked m
      have := card_le_univ S
      have sub : allows m ⊆ S.biUnion allows := fun x hx => mem_biUnion.mpr ⟨m, hm, hx⟩
      exact le_trans (by omega : S.card ≤ (allows m).card) (card_le_card sub)
  obtain ⟨f, inj, hf⟩ := (all_card_le_biUnion_card_iff_existsInjective' allows).mp hall
  let parent : M ↪ Fin (n+1) := ⟨f, inj⟩
  let attached (i : Fin (n+1)) := univ.filter fun m => parent m = i
  let extra (i) := (attached i).biUnion hit
  let block (i) := forbid i ∪ extra i
  have get (i y) : y ∈ extra i ↔ ∃ m, parent m = i ∧ y ∈ hit m := by simp [extra, attached]
  have erow (i) : (extra i).card ≤ b := by
    have one : (attached i).card ≤ 1 := card_le_one_iff.mpr fun {_ _} hx hy =>
      parent.injective ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
    exact (card_biUnion_le_card_mul _ _ b (fun m _ => markedHits m)).trans
      ((Nat.mul_le_mul_right b one).trans_eq (one_mul _))
  have ecol (y) : (univ.filter fun i => y ∈ extra i).card ≤ b := by
    have sub : (univ.filter fun i => y ∈ extra i) ⊆ (univ.filter fun m => y ∈ hit m).image parent := by
      intro i hi
      obtain ⟨m, hm, hy⟩ := (get _ _).mp (mem_filter.mp hi).2
      exact mem_image.mpr ⟨m, mem_filter.mpr ⟨mem_univ _, hy⟩, hm⟩
    exact (card_le_card sub).trans (card_image_le.trans (unmarkedHits _))
  have rows (i) : (block i).card ≤ r+b := (card_union_le _ _).trans (Nat.add_le_add (badColor i) (erow i))
  have cols (y) : (univ.filter fun i => y ∈ block i).card ≤ s+b := by
    have eq : (univ.filter fun i => y ∈ block i) =
        (univ.filter fun i => y ∈ forbid i) ∪ (univ.filter fun i => y ∈ extra i) := by
      ext i
      simp [block]
    rw [eq]
    exact (card_union_le _ _).trans (Nat.add_le_add (badPath y) (ecol y))
  obtain ⟨p, hp, compatible⟩ := assign K block size rows cols degree (by omega)
  have both (i : Fin n) : (p i ∉ forbid i.castSucc ∧ p i ∉ extra i.castSucc) ∧
      (p i ∉ forbid i.succ ∧ p i ∉ extra i.succ) := by simpa [block] using hp i
  refine ⟨parent, p, fun m => ?_, fun i => ⟨(both i).1.1, (both i).2.1⟩, compatible, ?_⟩
  · exact mem_compl.mp (hf m)
  · intro m i h x
    rcases h with ha | hb
    · exact (both i).1.2 ((get _ _).mpr ⟨m, ha, x⟩)
    · exact (both i).2.2 ((get _ _).mpr ⟨m, hb, x⟩)

end Conformability.PathChain
