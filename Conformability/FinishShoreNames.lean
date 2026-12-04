import Conformability.RecolorLowGroups
import Mathlib.Data.Fintype.EquivFin

/-! Complete previously named vertex groups on a shore, preserving every fixed name. -/

namespace Conformability

open SimpleGraph Finset
open scoped Classical

/-- Each as yet unnamed group receives a different allowable name, while
the specified injective names are held fixed. The occurrence bounds count
actual vertices that exclude a name. -/
theorem finish_shore_names {V I C : Type*} [Fintype V] [Fintype I] [Fintype C]
    (group : V → I) (F : Finset I) (fixed : ↥F ↪ C) (ban : V → Finset C)
    (t k : ℕ) (size : Fintype.card I=Fintype.card C)
    (pairs : ∀ i ∉ F, (univ.filter (fun v => group v=i)).card ≤ 2)
    (legal : ∀ i : F, ∀ v, group v=i.val → fixed i ∉ ban v)
    (row : ∀ v, group v ∉ F → (ban v).card ≤ t)
    (col : ∀ c, (univ.filter (fun v => group v ∉ F ∧ c ∈ ban v)).card ≤ k)
    (room : 2*t+k+F.card < Fintype.card C) :
    ∃ assign : I ≃ C, (∀ i : F, assign i.val=fixed i) ∧ ∀ v, assign (group v) ∉ ban v := by
  classical
  let used := univ.map fixed
  let L := Fᶜ
  let T := usedᶜ
  let members (i : L) := univ.filter (fun v => group v=i.val)
  let bad (v : V) := univ.filter (fun c : T => group v ∉ F ∧ c.val ∈ ban v)
  have sizeU : used.card=F.card := by simp [used]
  have sizeT : Fintype.card ↥T=Fintype.card C-F.card := by rw [Fintype.card_coe,card_compl,sizeU]
  have sizeL : Fintype.card ↥L=Fintype.card I-F.card := by rw [Fintype.card_coe,card_compl]
  obtain ⟨pick,ok⟩ := label_low_groups members bad (fun i j v vi vj =>
    Subtype.ext ((mem_filter.mp vi).2.symm.trans (mem_filter.mp vj).2))
    (fun i => pairs i.val (mem_compl.mp i.property)) t k (by
      intro i v hv
      have right : group v=i.val := (mem_filter.mp hv).2
      have bd : (bad v).card ≤ (ban v).card := card_le_card_of_injOn Subtype.val
        (fun c hc => (mem_filter.mp hc).2.2) Subtype.val_injective.injOn
      exact bd.trans (row v (right ▸ mem_compl.mp i.property))) (by
      intro c
      apply (card_le_card ?_).trans (col c.val)
      intro v hv
      simp only [bad,mem_filter,mem_univ,true_and] at hv
      exact mem_filter.mpr ⟨mem_univ _,hv⟩)
    (by rw [sizeL,sizeT,size]) (by rw [sizeT];omega)
  let label (i : I) := if h : i ∈ F then fixed ⟨i,h⟩ else (pick ⟨i,mem_compl.mpr h⟩).val
  have old (i : F) : label i.val=fixed i := by simp [label,i.property]
  have fresh (i : L) : label i.val=(pick i).val := by simp [label,mem_compl.mp i.property]
  have inj : Function.Injective label := by
    intro i j eq
    by_cases ii : i ∈ F <;> by_cases jj : j ∈ F
    · exact congrArg Subtype.val (fixed.injective (((old ⟨i,ii⟩).symm.trans eq).trans (old ⟨j,jj⟩)))
    · have h := ((old ⟨i,ii⟩).symm.trans eq).trans (fresh ⟨j,mem_compl.mpr jj⟩)
      exact False.elim ((mem_compl.mp (pick ⟨j,mem_compl.mpr jj⟩).property) (mem_map.mpr ⟨⟨i,ii⟩,mem_univ _,h⟩))
    · have h := ((old ⟨j,jj⟩).symm.trans eq.symm).trans (fresh ⟨i,mem_compl.mpr ii⟩)
      exact False.elim ((mem_compl.mp (pick ⟨i,mem_compl.mpr ii⟩).property) (mem_map.mpr ⟨⟨j,jj⟩,mem_univ _,h⟩))
    · have h := ((fresh ⟨i,mem_compl.mpr ii⟩).symm.trans eq).trans (fresh ⟨j,mem_compl.mpr jj⟩)
      exact congrArg Subtype.val (pick.injective (Subtype.ext h))
  let e := Equiv.ofBijective label ((Fintype.bijective_iff_injective_and_card label).mpr ⟨inj,size⟩)
  refine ⟨e,old,fun v => ?_⟩
  by_cases xv : group v ∈ F
  · change label (group v) ∉ ban v
    rw [show label (group v)=fixed ⟨group v,xv⟩ from old ⟨group v,xv⟩]
    exact legal ⟨group v,xv⟩ v rfl
  · let i : L := ⟨group v,mem_compl.mpr xv⟩
    change label (group v) ∉ ban v
    rw [show label (group v)=(pick i).val from fresh i]
    exact fun h => ok i v (mem_filter.mpr ⟨mem_univ _,rfl⟩) (mem_filter.mpr ⟨mem_univ _,xv,h⟩)

end Conformability
