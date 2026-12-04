import Conformability.SmallExteriorColoring
import Conformability.PhysicalBoundaryLists

namespace Conformability

open SimpleGraph Finset
open scoped Classical
open private splitDegree from Conformability.OddCorePreparation
open private filter_size from Conformability.PhysicalBoundaryLists

variable {S X : Type*} [Fintype S] [Fintype X] {G : SimpleGraph (S ⊕ X)} [DecidableRel G.Adj]
    {D k : ℕ} {A : Finset S} {O : Finset (Fin (D+1))}

/-- The inner neighbors of an exterior vertex are in bijection with its
incident crossing edges. -/
theorem crossing_inner_neighbors (G : SimpleGraph (S ⊕ X)) [DecidableRel G.Adj] (x : X) :
    (univ.filter (fun v : S => G.Adj (.inl v) (.inr x))).card = (crossingAtOuter G x).card := by
  classical
  apply card_bij (fun v hv => (⟨(v,x),(mem_filter.mp hv).2⟩ : CrossingAt G))
  · intro v hv; exact mem_filter.mpr ⟨mem_univ _,rfl⟩
  · intro v _ w _ eq; exact congrArg (fun e : CrossingAt G => e.val.1) eq
  · rintro ⟨⟨v,y⟩,h⟩ hy
    have eq : y=x := (mem_filter.mp hy).2
    subst y
    exact ⟨v,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩

namespace PhysicalBoundaryData

/-- On a small exterior, the coloring of the physical boundary supplies
every prohibition needed for choosing the vertex groups. No initial vertex
coloring, matching or assignment of groups is required. -/
theorem color_small_exterior (p : PhysicalBoundaryData G D A univ O k)
    (I : Finset (Fin (D+1))) (m d t : ℕ) (cap : ∀ v, G.degree v ≤ D)
    (sizeS : Fintype.card S = D+1+m) (sizeI : I.card+m = D+1)
    (inner : ∀ v, D-(shoreGraph G).degree v ≤ d)
    (outer : ∀ v, (crossingAtOuter G v).card ≤ d)
    (hi : ∀ v ∈ A, I.card+A.card ≤ D-(shoreGraph G).degree v)
    (lo : ∀ v ∉ A, D-(shoreGraph G).degree v ≤ t)
    (scarce : 2*k+2*A.card+Fintype.card X ≤ m)
    (attach : I.card+A.card+d+Fintype.card X ≤ D+1)
    (room : (d+A.card+Fintype.card X)+2*t+(2*k+A.card+Fintype.card X)+I.card < D+1) :
    ∃ c : G.Coloring (Fin (D+1)), (∀ v, c v ∉ p.ban v) ∧ Function.Injective (fun x : X => c (.inr x)) ∧
      ∀ i, (univ.filter (fun v : S => c (.inl v) = i)).card = if i ∈ I then 1 else 2 := by
  classical
  let J := shoreGraph G
  let allow (v : S) (i : I) := i.val ∉ p.ban (.inl v)
  have cols i := p.ban_columns i
  simp only [card_univ] at cols
  obtain ⟨j⟩ := small_exterior_groups (q := D+1) G A allow m sizeS (by simpa only [Fintype.card_coe] using sizeI)
    (fun s => D-J.degree s) (by
      intro v
      rw [degree_compl,sizeS]
      have h := splitDegree G v
      have := cap (.inl v)
      change m+(D-(shoreGraph G).degree v) ≤ _
      omega) (by
      intro v hv
      have := hi v hv
      change D+1+A.card ≤ m+(D-(shoreGraph G).degree v)
      omega) (by
      intro v hv
      have incl : (univ.filter (fun i : I => ¬allow v i)).card ≤ (p.ban (.inl v)).card :=
        card_le_card_of_injOn Subtype.val
          (fun i he => Classical.not_not.mp (mem_filter.mp he).2) Subtype.val_injective.injOn
      exact (filter_size _ _ _ _).le.trans (incl.trans ((p.ban_inner v cap).2 hv))) (by
      intro i
      have count : (univ.filter (fun s : S => ¬allow s i)).card ≤ 2*k+A.card+Fintype.card X := by
        apply le_trans _ (cols i.val)
        apply card_le_card_of_injOn Sum.inl
        · intro v hv; exact mem_filter.mpr ⟨mem_univ _,Classical.not_not.mp (mem_filter.mp hv).2⟩
        · exact Sum.inl_injective.injOn
      apply le_trans (Nat.add_le_add_right ((filter_size _ _ _ _).le.trans count) _)
      omega) (by
      intro x
      rw [Fintype.card_coe]
      apply le_trans (b := I.card+A.card+(crossingAtOuter G x).card+Fintype.card X)
      · exact Nat.add_le_add_right (Nat.add_le_add_left ((filter_size _ _ _ _).trans
          (crossing_inner_neighbors G x)).le _) _
      have := outer x
      omega)
  apply color_small_exterior_groups G A I p.ban j (d+A.card+Fintype.card X) t (2*k+A.card+Fintype.card X)
  · rintro (v|x) _
    · have h := (p.ban_inner v cap).1
      have := inner v
      omega
    · have h := p.ban_outer x cap
      rw [card_univ] at h
      have := outer x
      omega
  · rintro (v|x) h
    · have low : v ∉ A := by simpa using h
      exact ((p.ban_inner v cap).2 low).trans (lo v low)
    · simp at h
  · exact fun i _ => cols i
  · exact room

end PhysicalBoundaryData

end Conformability
