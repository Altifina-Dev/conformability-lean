import Conformability.RepartitionMatchings

namespace Conformability

open Finset
open scoped Classical

private theorem avoid_one_request {E L R C : Type*} [Fintype E]
    {l : E → L} {r : E → R} {c : E → C} (proper : RequestMatching l r c)
    (e : E) (i : C) (three : 3 ≤ (requestClass c i).card) :
    ∃ f, c f = i ∧ l f ≠ l e ∧ r f ≠ r e := by
  classical
  by_contra! no
  let T := requestClass c i
  let atLeft (v : T) : Bool := decide (l v.val = l e)
  have inject : Function.Injective atLeft := by
    intro x y heq
    have hx := mem_requestClass.mp x.property
    have hy := mem_requestClass.mp y.property
    apply Subtype.ext
    apply proper _ _ (hx.trans hy.symm)
    by_cases h : l x.val = l e
    · have h' : l y.val = l e := by simpa [atLeft, h] using heq.symm
      exact .inl (h.trans h'.symm)
    · have h' : l y.val ≠ l e := by simpa [atLeft, h] using heq.symm
      exact .inr ((no x.val hx h).trans (no y.val hy h').symm)
  have card : T.card ≤ 2 := by simpa using Fintype.card_le_of_injective atLeft inject
  change (requestClass c i).card ≤ 2 at card
  omega

/-- Pair a prescribed even set of odd matchings. Take one edge from each
of the two matchings in a pair and give the two disjoint edges a fresh
color. Exactly the specified old colors change parity. -/
theorem reduce_odd_matchings {E L R C : Type*} [Fintype E] [Fintype C]
    (l : E → L) (r : E → R) (c : E → C) (proper : RequestMatching l r c)
    (K : Finset C) (k : ℕ) (size : K.card = 2*k)
    (large : ∀ i ∈ K, 3 ≤ (requestClass c i).card) :
    ∃ c' : E → C ⊕ Fin k, RequestMatching l r c' ∧
      (∀ i, (requestClass c' (.inl i)).card + (if i ∈ K then 1 else 0) =
        (requestClass c i).card) ∧ ∀ j, (requestClass c' (.inr j)).card = 2 := by
  classical
  let src : Fin k × Bool ≃ K := Fintype.equivOfCardEq (by simpa [Nat.mul_comm] using size.symm)
  let col (u : Fin k × Bool) : C := (src u).val
  have ci : Function.Injective col := Subtype.val_injective.comp src.injective
  have find (j : Fin k) : ∃ e f, c e = col (j,false) ∧ c f = col (j,true) ∧
      l f ≠ l e ∧ r f ≠ r e := by
    have pos := large _ (src (j,false)).property
    obtain ⟨e, he⟩ := card_pos.mp (show 0 < (requestClass c (col (j,false))).card by
      exact lt_of_lt_of_le (by decide : 0 < 3) pos)
    obtain ⟨f, hf, hl, hr⟩ := avoid_one_request proper e _ (large _ (src (j,true)).property)
    exact ⟨e,f,mem_requestClass.mp he,hf,hl,hr⟩
  choose e f he hf hl hr using find
  let pick (u : Fin k × Bool) := if u.2 then f u.1 else e u.1
  have oldCol (u : Fin k × Bool) : c (pick u) = col u := by
    obtain ⟨j,b⟩ := u
    cases b <;> simp [pick, he, hf]
  have inj : Function.Injective pick := fun x y h =>
    ci ((oldCol x).symm.trans ((congrArg c h).trans (oldCol y)))
  let emb : Fin k × Bool ↪ E := ⟨pick,inj⟩
  have compatible : RequestMatching (l ∘ emb) (r ∘ emb) Prod.fst := by
    rintro ⟨j,b⟩ ⟨j',b'⟩ (h : j=j') hsame
    subst j'
    cases b <;> cases b' <;> try rfl
    · rcases hsame with h | h
      · exact False.elim (hl j h.symm)
      · exact False.elim (hr j h.symm)
    · rcases hsame with h | h
      · exact False.elim (hl j h)
      · exact False.elim (hr j h)
  obtain ⟨c', hp, _, hleft, hright⟩ :=
    repartition_chosen_edges l r c proper emb Prod.fst compatible
  refine ⟨c',hp,?_,?_⟩
  · intro i
    have num : (requestClass (c ∘ emb) i).card = if i ∈ K then 1 else 0 := by
      by_cases hi : i ∈ K
      · let u := src.symm ⟨i,hi⟩
        have atU : col u = i := congrArg Subtype.val (src.apply_symm_apply ⟨i,hi⟩)
        have eq : requestClass (c ∘ emb) i = {u} := by
          ext v
          simp only [mem_requestClass, mem_singleton, Function.comp_apply]
          change c (pick v) = i ↔ v = u
          rw [oldCol, ← atU]
          exact ci.eq_iff
        simp [eq,hi]
      · have eq : requestClass (c ∘ emb) i = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro v hv
          have h : col v = i := (oldCol v).symm.trans ((mem_requestClass (c := c ∘ emb)).mp hv)
          exact hi (h ▸ (src v).property)
        simp [eq,hi]
    simpa only [num] using hleft i
  · intro j
    rw [hright]
    let pair (b : Bool) : Fin k × Bool := (j,b)
    have eq : requestClass (Prod.fst : Fin k × Bool → Fin k) j = univ.image pair := by
      ext u
      obtain ⟨i,b⟩ := u
      cases b <;> simp [pair]
    rw [eq,card_image_of_injective _ (fun x y h => congrArg Prod.snd h)]
    simp

end Conformability
