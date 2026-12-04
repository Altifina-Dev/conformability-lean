import Conformability.ModerateBoundaryColoring

namespace Conformability

open SimpleGraph Finset
open scoped Classical

variable {E L R T : Type*} [Fintype E] [Fintype L] [Fintype R] [Fintype T]

/-- With few odd labels, split one edge off each odd class. Its remainder
is even. The labels left unused suffice to color all extra edges without
using any of the odd labels there. -/
theorem rare_odd_labels (l : E → L) (r : E → R) (D : ℕ) (H : SimpleGraph T)
    (k : ℕ) (degree : ∀ t, H.degree t ≤ k) (O : Finset (Fin (D+1)))
    (room : 12*(O.card+k+2) ≤ D) (s : ℕ) (pos : 0 < s) (seeds : 2*s ≤ D)
    (lm : ∀ a, Fintype.card {b // l b=a} ≤ s) (rm : ∀ a, Fintype.card {b // r b=a} ≤ s)
    (edges : s ≤ Fintype.card E) (pmax : O.card ≤ Fintype.card E)
    (parity : O.card%2 = Fintype.card E%2) (base : 2*s ≤ Fintype.card E + O.card) :
    ∃ (c : E → Fin (D+1)) (f : H.Coloring (Fin (D+1))), RequestMatching l r c ∧
      (∀ i, (requestClass c i).card%2=1 ↔ i∈O) ∧ (∀ i∈O, (requestClass c i).card=1) ∧
      (∀ i, s*(requestClass c i).card ≤ Fintype.card E+s) ∧
      ∀ t, f t∉O ∧ ∀ e, f t ≠ c e := by
  classical
  let m := D+1-(O.card+k+1)
  obtain ⟨O₀,_,count⟩ := exists_subset_card_eq (s := (univ : Finset (Fin m))) (n := O.card)
    (by rw [card_univ,Fintype.card_fin]; dsimp [m]; omega)
  obtain ⟨col,proper,odd,small⟩ := prescribed_request_parity l r s pos O₀ lm rm edges (by rwa [count])
    (by rwa [count]) (by rwa [count]) (by rw [Fintype.card_fin]; dsimp [m]; omega)
    (.inl (by rw [Fintype.card_fin,count]; dsimp [m]; omega))
  let take (i : Fin m) : ℕ := if i∈O₀ then 1 else 0
  have fits (i : Fin m) : take i ≤ (requestClass col i).card := by
    by_cases h : i∈O₀
    · have h' := (odd i).mpr h; simp only [take,h,ite_true]; omega
    · simp [take,h]
  obtain ⟨g,gp,old,single⟩ := split_request_classes l r col proper take fits
  let J := Fin m ⊕ (Σ i, Fin (take i))
  have card : Fintype.card J = m+O.card := by simp [J,take,count]
  have even (i : Fin m) : (requestClass g (.inl i)).card%2=0 := by
    have h := old i
    by_cases hi : i∈O₀
    · have hh := (odd i).mpr hi; simp only [take,hi,ite_true] at h; omega
    · have hh := mt (odd i).mp hi; simp only [take,hi,ite_false] at h; omega
  have many : (∑ j, (requestClass g j).card%2)=O.card := by
    rw [Fintype.sum_sum_type]
    simp [even,single,take,count]
  obtain ⟨h,c,hp,rename,par,kept,unused⟩ := prescribe_odd_labels l r g gp O (by
    change Fintype.card J ≤ _; rw [card,Fintype.card_fin]; dsimp [m]; omega) many
  let B := (univ.image h)ᶜ
  have plenty : k+1 ≤ B.card := by
    simp only [B,card_compl,card_image_of_injective _ h.injective,card_univ,Fintype.card_fin]
    change k+1 ≤ D+1-Fintype.card J
    rw [card]; dsimp [m]; omega
  obtain ⟨f,free,_⟩ := list_coloring_with_cap H (fun _ => B) 1 (Fintype.card T)
    (fun t => (Nat.add_le_add_right (degree t) 1).trans plenty) (by simp)
  have no (t) : f t ∉ Set.range h := by
    rintro ⟨z,eq⟩
    exact mem_compl.mp (free t) (mem_image.mpr ⟨z,mem_univ _,eq⟩)
  refine ⟨c,f,hp,par,?_,?_,?_⟩
  · intro j hj
    have o := (par j).mpr hj
    by_cases here : j∈Set.range h
    · obtain ⟨z,rfl⟩ := here
      rw [kept] at o ⊢
      rcases z with i|u
      · have := even i; omega
      · exact single u
    · simp [unused _ here] at o
  · intro j
    by_cases here : j∈Set.range h
    · obtain ⟨z,rfl⟩ := here
      rw [kept]
      rcases z with i|u
      · exact (Nat.mul_le_mul_left s (Nat.le.intro (old i))).trans (small i)
      · rw [single,mul_one]; omega
    · simp [unused _ here]
  · intro t
    have blank := unused _ (no t)
    refine ⟨fun hit => ?_,fun e eq => no t ⟨g e,(rename e).symm.trans eq.symm⟩⟩
    have h := (par _).mpr hit
    simp [blank] at h

end Conformability
