import Conformability.OrdinaryCrossingCore

namespace Conformability.BipartiteAuxiliary

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem remaining_half_walks (A : Finset V) (D t : ℕ) (cap : ∀ v, G.degree v ≤ D)
    (small : ∀ v, D-(crossNeighbors G A v).card ≤ t) (dense : 5*max A.card Aᶜ.card ≤ 6*(D-t))
    {u v : V} (hu : u ∈ A) (hv : v ∈ Aᶜ) :
    (1/2:ℝ)*((max A.card Aᶜ.card:ℕ):ℝ)^2 ≤ ((remaining G A ∅).finsetWalkLength 3 u v).card := by
  let R := remaining G A ∅
  let x : Ordinary (∅ : Finset V) := ⟨u,notMem_empty _⟩
  let y : Ordinary (∅ : Finset V) := ⟨v,notMem_empty _⟩
  have lower := core_half_walks G A ∅ D t cap (fun z _ => small z) (by simpa using dense)
    (u := x) (v := y) hu (mem_compl.mp hv)
  let incl := SimpleGraph.Embedding.induce (G := R) {v | v ∉ (∅ : Finset V)}
  have bound : ((core G A ∅).finsetWalkLength 3 x y).card ≤ (R.finsetWalkLength 3 u v).card := by
    rw [← SimpleGraph.card_set_walk_length_eq, ← SimpleGraph.card_set_walk_length_eq]
    apply Fintype.card_le_of_injective (fun p => ⟨p.val.map incl.toHom, by
      change (p.val.map incl.toHom).length = 3
      exact (Walk.length_map _ _).trans p.property⟩)
    intro p q eq
    exact Subtype.ext (Walk.map_injective_of_injective incl.injective _ _ (congrArg Subtype.val eq))
  simpa only [sdiff_empty] using lower.trans (by exact_mod_cast bound)

end Conformability.BipartiteAuxiliary
