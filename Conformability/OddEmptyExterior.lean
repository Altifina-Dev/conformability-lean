import Conformability.AdmissibleOddCore

/-! Changes to legal omissions at the odd-order boundary in one-core Step 3. -/

namespace Conformability

open Finset SimpleGraph
open scoped Classical
open private classSet from Conformability.Exchange

/-- At the equality endpoint all exterior vertices are absent. An inner
realization then suffices for any choice of omissions avoiding the vertex colors. -/
theorem OddCorePreparation.complete_with_changed_omissions {S U : Type*} [Fintype S] [Fintype U]
    {G : SimpleGraph (S ⊕ U)} [DecidableRel G.Adj] {D : ℕ} (p : OddCorePreparation G D)
    (order : Fintype.card S + Fintype.card U + 1 ≤ 2*D) (B : S → Finset (Fin (D+1)))
    (same : Fintype.card S+1 < 2*D → B = coreOmissions p.boundary)
    (f : (shoreGraph G).lineGraph.Coloring (Fin (D+1)))
    (realizes : Overfull.Realizes (shoreGraph G) (fun s => {i | s ∉ augmentedClass p.inner B i}) f) :
    Nonempty (TotalColoring G (D+1)) := by
  classical
  by_cases slack : Fintype.card S+1 < 2*D
  · rw [same slack] at realizes
    apply p.complete f
    intro s i
    simpa [OddCorePreparation.palette,augmentedClass,classSet,eq_comm,and_comm] using realizes s i
  · have empty : Fintype.card U = 0 := by omega
    let : IsEmpty U := Fintype.card_eq_zero_iff.mp empty
    let incl : S ⊕ U → S := Sum.elim id isEmptyElim
    have inj : Function.Injective incl := by
      rintro (s|u) (t|v) eq
      · exact congrArg Sum.inl eq
      · exact isEmptyElim v
      · exact isEmptyElim u
      · exact isEmptyElim u
    have sub : Occurs G (shoreGraph G) := by
      refine ⟨⟨incl,inj⟩,?_⟩
      rintro (s|u) (t|v) edge
      · exact edge
      · exact isEmptyElim v
      · exact isEmptyElim u
      · exact isEmptyElim u
    have t : TotalColoring (shoreGraph G) (D+1) := by
      refine ⟨p.inner,f,?_⟩
      intro e s hs eq
      have request := (realizes s (f e)).mpr ⟨e,hs,rfl⟩
      exact request (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,eq⟩))
    exact t.of_occurs sub

end Conformability
