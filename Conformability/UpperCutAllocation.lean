import Conformability.MissingCutGraph
import Conformability.GlobalUpperAssignment
import Conformability.UpperBaseMargin

/-! The upper endpoint of the §6 allocation on the physical auxiliary graph. -/

namespace Conformability.BipartiteAuxiliary

open Finset SimpleGraph ExceptionalEdges
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem exists_upper_cut_allocation (A U : Finset V) (D k c m : ℕ) (cap : ∀ v, G.degree v ≤ D)
    (pos : 1 ≤ c) (part₁ : A.card+1 = D+c) (part₂ : Aᶜ.card+c = D)
    (missing : edgeCutSize G A+m=A.card*Aᶜ.card) (half : 2*k ≤ D+1)
    (largeFamilies : k+U.card ≤ D) (largeFirst : U.card+1 ≤ k)
    (margin : 6*U.card+1 < k-c) (enough : k-c ≤ m)
    (inside : ∀ x ∈ U, ((G.neighborFinset x).filter (fun v => x ∈ A ↔ v ∈ A)).card ≤ k) :
    let J := graph G A U D
    let C := exceptional G U D
    let w := signedEdge (sign G A U D)
    ∃ (z : Option V) (F : Finset (Sym2 (Vertex G D))), F ⊆ J.edgeFinset ∧
      F ∩ inner J C = fixedFirst G A U D z ∧ (∀ u ∈ C, (J.incidenceFinset u ∩ F).card=k) ∧
      ((Aᶜ \ U).card:ℤ)+k*(((A \ U).card:ℤ)-(Aᶜ \ U).card) ≤ ∑ e ∈ F,w e := by
  intro J C w
  let M := missingGraph G A
  have num := missing_edge_count G A
  have mEq : M.edgeFinset.card=m := by change M.edgeFinset.card+_=_ at num; omega
  have kOwn (x : V) : k ≤ ownFamily A x D k := by dsimp [ownFamily]; split <;> omega
  have hi (x : V) : ownFamily A x D k+U.card ≤ D := by dsimp [ownFamily]; split <;> omega
  have gap (x : V) : D-(crossNeighbors G A x).card ≤ c+M.degree x := by
    have d := missing_degree G A x
    change M.degree x+_= _ at d
    by_cases h : x ∈ A <;> simp only [h,↓reduceIte] at d <;> omega
  obtain ⟨z,F,sub,fix,q,cost⟩ := upper_assignment_loss G A U D k c (k-c) M cap (by omega)
    (fun x _ => (show U.card ≤ k by omega).trans (kOwn x)) (fun x _ => hi x)
    (fun x _ => (show c+(k-c) ≤ k by omega).trans (kOwn x)) (fun x hx => (inside x hx).trans (kOwn x))
    (fun x _ => gap x) margin (mEq ▸ enough)
  have initial := upperBase_margin G A U D k c m cap pos part₁ part₂ missing half
  have kr : ((k-c:ℕ):ℤ) = (k:ℤ)-c := by omega
  rw [mEq,kr] at cost
  refine ⟨z,F,sub,fix,q,reaches_ordinary_target G A U D k F sub q ?_⟩
  omega

end Conformability.BipartiteAuxiliary
