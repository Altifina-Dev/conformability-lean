import Conformability.PhysicalCrossingTree

namespace Conformability.CrossingSelection
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {D : ℕ}

/-- A balanced indexing of the host vertices lets the same tree assignment
handle the two cases in which all palette exceptions per color are sparse. -/
private theorem balanced_index (order : Fintype.card V≤2*(D+1)) :
    ∃ c : V → Fin (D+1), ∀ i, (univ.filter (fun v => c v=i)).card≤2 := by
  classical
  have n : Fintype.card (Fin (D+1) × Fin 2)=2*(D+1) := by simp [Nat.mul_comm]
  let e := (Fintype.equivFin V).toEmbedding.trans ((Fin.castLEEmb order).trans (Fintype.equivFinOfCardEq n).symm.toEmbedding)
  refine ⟨fun v => (e v).1,?_⟩
  intro i
  let S := univ.filter (fun v => (e v).1=i)
  have f : Function.Injective (fun v : S => (e v.val).2) := by
    intro x y he
    exact Subtype.ext (e.injective (Prod.ext (((mem_filter.mp x.property).2).trans (mem_filter.mp y.property).2.symm) he))
  simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective _ f

theorem physical_tree_of_ordinary_crossings {A B Z : Finset V} (F : Family G A B D)
    (left : ∀ j e a, (F.path j).Uses e → (a.val∈e.val ↔ F.start j=a ∧ e=(F.path j).first))
    (right : ∀ j e b, (F.path j).Uses e → (b.val∈e.val ↔ F.finish j=b ∧ e=(F.path j).last))
    (clean : ∀ j v, (F.path j).Touches v → v∉Z)
    (P : V → Finset (Fin (D+1))) (r f h : ℕ) (large : 2700≤D+1) (order : Fintype.card V≤2*(D+1))
    (load : ∀ v, (univ.filter (fun j => (F.path j).Touches v)).card≤r)
    (rScale : 300*(r+1)≤D+1) (fScale : 300*f≤D+1) (hScale : 18*h*r≤D)
    (extras : ∀ l, (univ.filter (fun v => v∉Z ∧ l∉P v)).card≤h)
    (limited : ∀ v∉Z, (P v)ᶜ.card≤f) :
    Nonempty (PhysicalCrossingTree G A B Z D P) := by
  classical
  obtain ⟨c,small⟩ := balanced_index order
  have none : markedLabels F.path c=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro l hl
    have big := (mem_filter.mp hl).2
    let L := univ.filter (fun v => c v=l)
    let hit (v : V) := univ.filter (fun j => (F.path j).Touches v)
    have sub : classPaths F.path c l⊆L.biUnion hit := by
      intro j hj
      simp only [classPaths,mem_filter,mem_univ,true_and] at hj
      obtain ⟨v,hv,eq⟩ := hj
      exact mem_biUnion.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,eq⟩,mem_filter.mpr ⟨mem_univ _,hv⟩⟩
    have sum := (card_biUnion_le (s:=L) (t:=hit)).trans (sum_le_sum (fun v _ => load v))
    simp only [sum_const,Nat.nsmul_eq_mul] at sum
    have bd := (card_le_card sub).trans (sum.trans (Nat.mul_le_mul_right r (small l)))
    rw [Fintype.card_fin] at big
    omega
  let Q : (∅ : Finset (Fin (D+1))) → MarkedCrossing G A B := fun m => (notMem_empty _ m.property).elim
  let X (l : Fin (D+1)) := univ.filter (fun v => v∉Z ∧ l∉P v)
  apply physical_tree_of_marked_crossings F c univ ∅ Q (by simp) none.symm left right
    (fun j _ => clean j) (fun l => (notMem_empty _ l.property).elim)
    (fun l => (notMem_empty _ l.property).elim) (fun _ _ l => (notMem_empty _ l.property).elim) P X r f h
    large load rScale fScale hScale extras (fun v vz l h => Or.inr (mem_filter.mpr ⟨mem_univ _,vz,h⟩)) limited
  exact fun l => (notMem_empty _ l.property).elim
end Conformability.CrossingSelection
