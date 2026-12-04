import Conformability.SmallExteriorGroups
import Conformability.GroupOmissionCounts

namespace Conformability

open SimpleGraph Finset
open scoped Classical

private theorem filtered_size {A : Type*} (s : Finset A) (p : A → Prop) (a b : DecidablePred p) :
    (@Finset.filter A p a s).card = (@Finset.filter A p b s).card := by rw [Subsingleton.elim a b]

private theorem filtered_on_equal {A : Type*} (s t : Finset A) (p : A → Prop) (a b : DecidablePred p)
    (eq : s = t) : (@Finset.filter A p a s).card = (@Finset.filter A p b t).card := by
  subst t; exact filtered_size _ _ _ _

private theorem filter_forget {A : Type*} (s : Finset A) (p q : A → Prop)
    (a : DecidablePred (fun v => p v ∧ q v)) (b : DecidablePred q) :
    (@Finset.filter A (fun v => p v ∧ q v) a s).card ≤ (@Finset.filter A q b s).card := by
  apply card_le_card
  intro v hv
  simp only [mem_filter] at hv ⊢
  exact ⟨hv.1,hv.2.2⟩

variable {V X : Type*} [Fintype V] [Fintype X] {q : ℕ}

set_option maxHeartbeats 800000 in
/-- Color both shores in the small-exterior boundary preparation. The
singleton labels are exactly the prescribed set, the other labels occur
twice on the inner shore, and all prior incident colors are avoided. -/
theorem color_small_exterior_groups (G : SimpleGraph (V ⊕ X)) (Z : Finset V)
    (I : Finset (Fin q)) (ban : V ⊕ X → Finset (Fin q))
    (p : SmallExteriorGroups (q := q) G Z (fun (v : V) (i : ↥I) => i.val ∉ ban (.inl v)))
    (h l b : ℕ)
    (high : ∀ v ∈ Z.disjSum (univ : Finset X), (ban v).card ≤ h)
    (low : ∀ v ∉ Z.disjSum (univ : Finset X), (ban v).card ≤ l)
    (column : ∀ c ∉ I, (univ.filter (fun v => c ∈ ban v)).card ≤ b)
    (room : h+2*l+b+I.card < q) :
    ∃ c : G.Coloring (Fin q), (∀ v, c v ∉ ban v) ∧ Function.Injective (fun x : X => c (.inr x)) ∧
      ∀ i, (univ.filter (fun v : V => c (.inl v) = i)).card = if i ∈ I then 1 else 2 := by
  classical
  let B := groupExclusions (fun v => p.group v) ban
  let incl : ↥I ↪ Fin q := ⟨Subtype.val,Subtype.val_injective⟩
  have lab (i : Fin q) : i ∈ Set.range incl ↔ i ∈ I :=
    ⟨fun ⟨j,h⟩ => h ▸ j.property,fun hi => ⟨⟨i,hi⟩,rfl⟩⟩
  obtain ⟨e,fix,allow⟩ := label_boundary_groups p.single incl B rfl (by
    intro i hi
    obtain ⟨v,hv,bad⟩ := mem_groupExclusions.mp hi
    rcases v with v|x
    · exact (p.permitted v i hv).2 bad
    · exact p.exterior x i hv) (h+2*l) b
    (fun k _ => exclusion_row (fun v => p.group v) ban (Z.disjSum (univ : Finset X)) k h l high low
      ((filtered_size _ _ _ _).le.trans (p.oneHigh k)) (by
        apply le_trans _ (p.twoLow k)
        apply (filtered_on_equal _ _ _ _ _ ?_).le
        ext v
        simp only [mem_compl]))
    (fun i hi => (filter_forget _ _ _ _ _).trans ((exclusion_column (fun v => p.group v) ban i).trans
      ((filtered_size _ _ _ _).le.trans (column i (fun x => hi ((lab i).mpr x))))))
    (by simpa only [Fintype.card_coe,Fintype.card_fin] using room)
  let c : G.Coloring (Fin q) := Coloring.mk (G := G) (fun v => e (p.group v))
    (fun {x y} adj eq => p.group.valid adj (e.injective eq))
  have avoids v : c v ∉ ban v := fun hv => allow _ (mem_groupExclusions.mpr ⟨v,rfl,hv⟩)
  have extInj : Function.Injective (fun x : X => c (.inr x)) := by
    intro x y he
    change e (p.group (.inr x)) = e (p.group (.inr y)) at he
    have eq := e.injective he
    let k := p.group (.inr x)
    let Z' := Z.disjSum (univ : Finset X)
    have memX : Sum.inr x ∈ Z'.filter (fun v => p.group v = k) := mem_filter.mpr ⟨by simp [Z'],rfl⟩
    have memY : Sum.inr y ∈ Z'.filter (fun v => p.group v = k) := mem_filter.mpr ⟨by simp [Z'],eq.symm⟩
    exact Sum.inr.inj (card_le_one.mp (p.oneHigh k) _ memX _ memY)
  refine ⟨c,avoids,extInj,fun i => ?_⟩
  have same (v : V) : c (.inl v) = i ↔ p.group (.inl v) = e.symm i := e.eq_symm_apply.symm
  by_cases hi : i ∈ I
  · rw [ite_eq_left hi]
    let j : I := ⟨i,hi⟩
    have k : e.symm i = p.single j := e.symm_apply_eq.mpr (fix j).symm
    obtain ⟨w,hw,only⟩ := p.singleton j
    have eq : univ.filter (fun v : V => c (.inl v) = i) = {w} := by
      ext v
      simp only [mem_filter,mem_univ,true_and,mem_singleton,same,k]
      exact ⟨only v,fun h => h ▸ hw⟩
    simp [eq]
  · rw [ite_eq_right hi]
    have np : e.symm i ∉ Set.range p.single := by
      rintro ⟨j,hj⟩
      have eq := (fix j).symm.trans ((congrArg e hj).trans (e.apply_symm_apply i))
      exact hi (eq ▸ j.property)
    obtain ⟨v,w,ne,hv,hw,only⟩ := p.pairs _ np
    have eq : univ.filter (fun x : V => c (.inl x) = i) = {v,w} := by
      ext x
      simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton,same]
      exact ⟨only x,fun hh => hh.elim (fun h => h ▸ hv) (fun h => h ▸ hw)⟩
    simp [eq,ne]

end Conformability
