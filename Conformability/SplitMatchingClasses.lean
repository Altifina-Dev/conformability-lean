import Conformability.RepartitionMatchings

namespace Conformability

open Finset
open scoped Classical

/-- Split any prescribed number of edges off each old matching, giving
each of these edges its own color. The formula includes empty old classes. -/
theorem split_request_classes {E L R C : Type*} [Fintype E] [Fintype C]
    (l : E → L) (r : E → R) (c : E → C) (proper : RequestMatching l r c)
    (take : C → ℕ) (fits : ∀ i, take i ≤ (requestClass c i).card) :
    ∃ c' : E → C ⊕ (Σ i, Fin (take i)), RequestMatching l r c' ∧
      (∀ i, (requestClass c' (.inl i)).card + take i = (requestClass c i).card) ∧
      ∀ j, (requestClass c' (.inr j)).card = 1 := by
  classical
  let pickAt (i : C) (v : Fin (take i)) : requestClass c i :=
    (Fintype.equivFin (requestClass c i)).symm
      (v.castLE (by rw [Fintype.card_coe]; exact fits i))
  have pickInj (i : C) : Function.Injective (pickAt i) := by
    intro x y he
    have hh := (Fintype.equivFin (requestClass c i)).symm.injective he
    exact Fin.ext (congrArg (fun z : Fin (Fintype.card (requestClass c i)) => z.val) hh)
  let pick (u : Σ i, Fin (take i)) : E := (pickAt u.1 u.2).val
  have source (u : Σ i, Fin (take i)) : c (pick u) = u.1 :=
    mem_requestClass.mp (pickAt u.1 u.2).property
  have inj : Function.Injective pick := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    have eq : i = j := (source ⟨i,x⟩).symm.trans ((congrArg c h).trans (source ⟨j,y⟩))
    subst j
    exact congrArg (Sigma.mk i) (pickInj i (Subtype.ext h))
  let emb : (Σ i, Fin (take i)) ↪ E := ⟨pick,inj⟩
  obtain ⟨c', hp, _, hleft, hright⟩ :=
    repartition_chosen_edges l r c proper emb id (fun _ _ h _ => h)
  refine ⟨c',hp,?_,?_⟩
  · intro i
    have eq : c ∘ emb = Sigma.fst := funext source
    have slots : (requestClass (Sigma.fst : (Σ i, Fin (take i)) → C) i).card = take i := by
      let g (x : Fin (take i)) : Σ i, Fin (take i) := ⟨i,x⟩
      have image : requestClass (Sigma.fst : (Σ i, Fin (take i)) → C) i = univ.image g := by
        ext u
        obtain ⟨j,y⟩ := u
        simp only [mem_requestClass,mem_image,mem_univ,true_and]
        constructor
        · intro h
          subst j
          exact ⟨y,rfl⟩
        · rintro ⟨x,h⟩
          exact (congrArg Sigma.fst h).symm
      have inject : Function.Injective g := fun x y h => eq_of_heq (Sigma.mk.inj_iff.mp h).2
      rw [image,card_image_of_injective _ inject]
      simp
    simpa only [eq,slots] using hleft i
  · intro j
    rw [hright]
    have eq : requestClass (id : (Σ i, Fin (take i)) → _) j = {j} := by ext x; simp
    rw [eq,card_singleton]

/-- Splitting off the indicated number of singleton edges increases the
odd-class count in a matching of size d by exactly two per increment.
A positive even class is left odd as soon as its first increment is used. -/
def singletonEdges (d t : ℕ) : ℕ :=
  if t = 0 then 0 else 2*t - (1 - d%2)

theorem singletonEdges_count {d t : ℕ} (h : t ≤ d / 2) :
    singletonEdges d t ≤ d ∧
      singletonEdges d t + (d - singletonEdges d t)%2 = d%2 + 2*t ∧
      (0 < t → (d - singletonEdges d t)%2 = 1) := by
  unfold singletonEdges
  split_ifs <;> omega

end Conformability
