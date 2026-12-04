import Conformability.ModerateBoundaryColoring

namespace Conformability

open SimpleGraph Finset
open scoped Classical

variable {E T C : Type*} [Fintype E] [Fintype T] [Fintype C]

/-- Use only odd labels on the additional edges, except possibly one.
Choose the edge meeting most boundary edges first. Every other edge sees
few enough edges to admit a greedy choice among the odd labels. -/
theorem color_shore_edges_mostly_odd (H : SimpleGraph T) (c : E → C) (ends : T → Finset E)
    (O : Finset C) (spare : C) (fallback : ∀ t, O⊆(ends t).image c → spare∉(ends t).image c) (d k : ℕ)
    (overlap : ∀ i j, i ≠ j → ((ends i) ∩ (ends j)).card ≤ d)
    (degree : ∀ t, H.degree t ≤ k) (room : Fintype.card E+d+2*k+4 ≤ 2*O.card) :
    ∃ f : H.Coloring C, (∀ t, f t ∉ (ends t).image c) ∧
      (∀ t, f t ∉ O → f t=spare ∧ O⊆(ends t).image c) ∧
      ∀ t u, f t∉O → f u∉O → t=u := by
  classical
  have : Nonempty C := ⟨spare⟩
  by_cases existsT : Nonempty T
  · have all : (univ : Finset T).Nonempty := univ_nonempty_iff.mpr existsT
    obtain ⟨z,_,maximal⟩ := exists_max_image (univ : Finset T) (fun t => (ends t).card) all
    let B := (ends z).image c
    let avail := O\B
    let first := if h : avail.Nonempty then h.choose else spare
    have allowed : first∉B := by
      by_cases h : avail.Nonempty
      · rw [show first=h.choose from dite_eq_left h]
        exact (mem_sdiff.mp h.choose_spec).2
      · rw [show first=spare from dite_eq_right h]
        apply fallback z
        intro i hi
        by_contra outside
        exact h ⟨i,mem_sdiff.mpr ⟨hi,outside⟩⟩
    have allOdd (h : first∉O) : first=spare ∧ O⊆B := by
      have none : ¬avail.Nonempty := by
        intro a
        apply h
        rw [show first=a.choose from dite_eq_left a]
        exact (mem_sdiff.mp a.choose_spec).1
      refine ⟨dite_eq_right none,fun j hj => ?_⟩
      by_contra outside
      exact none ⟨j,mem_sdiff.mpr ⟨hj,outside⟩⟩
    let X := {t : T // t ≠ z}
    let K := H.comap (fun t : X => t.val)
    let row (t : X) := O\insert first ((ends t.val).image c)
    have cap (t : X) : K.degree t+1 ≤ (row t).card := by
      have h := maximal t.val (mem_univ t.val)
      have light : 2*(ends t.val).card ≤ Fintype.card E+d := le_of_not_gt (fun heavy =>
        t.property (tight_boundary_unique ends d overlap heavy (by omega)))
      have deg : K.degree t ≤ H.degree t.val := by
        rw [← K.card_neighborSet_eq_degree,← H.card_neighborSet_eq_degree]
        let incl (y : K.neighborSet t) : H.neighborSet t.val := ⟨y.val.val,y.property⟩
        exact Fintype.card_le_of_injective incl (fun u v he => Subtype.ext (Subtype.ext
          (congrArg (fun w : H.neighborSet t.val => w.val) he)))
      let banned := insert first ((ends t.val).image c)
      have inter := card_le_card (inter_subset_right (s₁ := O) (s₂ := banned))
      have total := card_inter_add_card_sdiff O banned
      have bound : banned.card ≤ (ends t.val).card+1 := (card_insert_le ..).trans (Nat.add_le_add_right card_image_le 1)
      change # (O \ banned) ≥ K.degree t+1
      have := degree t.val
      omega
    obtain ⟨g,hg,_⟩ := list_coloring_with_cap K row 1 (Fintype.card X) cap (by simp)
    let f (t : T) := if h : t=z then first else g ⟨t,h⟩
    have elsewhere {t : T} (h : t≠z) : f t = g ⟨t,h⟩ := dite_eq_right h
    have ordinary (t : X) : g t∈O ∧ g t≠first ∧ g t∉(ends t.val).image c := by
      have a := hg t
      simpa only [row,mem_sdiff,mem_insert,not_or] using a
    let paint := Coloring.mk (G := H) f (by
      intro t u adj eq
      by_cases tz : t=z
      · subst t
        exact (ordinary ⟨u,adj.ne.symm⟩).2.1 (by simpa [f,adj.ne.symm] using eq.symm)
      by_cases uz : u=z
      · subst u; exact (ordinary ⟨t,tz⟩).2.1 (by simpa [f,tz] using eq)
      exact g.valid (show K.Adj ⟨t,tz⟩ ⟨u,uz⟩ from adj) (by rwa [elsewhere tz,elsewhere uz] at eq))
    have atZ (t) (no : paint t∉O) : t=z := by
      by_contra ne
      apply no
      change f t ∈ O
      rw [elsewhere ne]
      exact (ordinary ⟨t,ne⟩).1
    refine ⟨paint,fun t => ?_,fun t ht => ?_,fun t u ht hu => (atZ _ ht).trans (atZ _ hu).symm⟩
    · by_cases eq : t=z
      · subst t; change f z ∉ B; simpa [f] using allowed
      · change f t ∉ _; rw [elsewhere eq]; exact (ordinary ⟨t,eq⟩).2.2
    · have tz := atZ _ ht
      subst t
      change f z ∉ O at ht
      change f z = spare ∧ O ⊆ B
      simpa only [f,dite_true] using allOdd (by simpa [f] using ht)
  · have : IsEmpty T := not_nonempty_iff.mp existsT
    exact ⟨Coloring.mk (G := H) isEmptyElim (fun {x _} _ => isEmptyElim x),
      fun t => isEmptyElim t,fun t => isEmptyElim t,fun t => isEmptyElim t⟩

end Conformability
