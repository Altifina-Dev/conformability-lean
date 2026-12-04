import Conformability.OneCoreMarkedWalks
import Conformability.FinitePaletteCompletion

/-! Realizing the palettes left after high-star preparation for §5.5. -/

namespace Conformability

open SimpleGraph Finset
open scoped Classical

/-- Apply the ordinary prescribed-palette theorem on the actual unmarked induced
graph. The initial walk supply is allowed on a different finite vertex set. -/
theorem finish_marked_core (b : ℝ) (bp : 0 < b) (ℓ : ℕ) (odd : Odd ℓ) (len : 3 ≤ ℓ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ,
    ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (W S : Finset V) (A : Finset ↥(S : Set V)) (D t : ℕ) (α : ℝ),
      α ≤ 1/6 → α*(ℓ:ℝ)*2^ℓ ≤ b → Fintype.card V ≤ 2*D →
      ((S \ W ∪ (W \ S)).card:ℝ)+A.card ≤ α*D → 2*(t+A.card) ≤ D →
      (∀ s ∉ A, D-(G.induce (S : Set V)).degree s ≤ t) →
      (∀ u v : W, b*(D:ℝ)^(ℓ-1) ≤ (((G.induce (W : Set V)).finsetWalkLength ℓ u v).card:ℝ)) →
      N ≤ Fintype.card (StarRemainder A) →
      ∀ P : StarRemainder A → Finset (Fin (D+1)),
        (∀ v, (P v).card=(afterStars (G.induce (S : Set V)) A).degree v) →
        (∀ i, Even ((univ.filter (fun v => i ∈ P v)).card)) →
        (∀ v, ((D+1-(P v).card:ℕ):ℝ) ≤ ε*Fintype.card (StarRemainder A)) →
        (∀ i, ((univ.filter (fun v => i ∉ P v)).card:ℝ) ≤ ε*Fintype.card (StarRemainder A)) →
        Nonempty (ListEdgeColoring (afterStars (G.induce (S : Set V)) A) P) := by
  classical
  have pos : 0 < b/2^(ℓ+6) := by positivity
  obtain ⟨ε,ep,N,finish⟩ := ordinary_palette_on_fintypes (b/2^(ℓ+6)) pos (ℓ+2)
    (odd.add_even (by decide)) (by omega)
  refine ⟨ε,ep,N,?_⟩
  intro V _ _ G _ W S A D t α small loss order close room low initial big P rows even rm cm
  have walks := marked_core_walk_density G S W A D ℓ t b α len bp.le small loss order close room low initial
  let R := afterStars (G.induce (S : Set V)) A
  obtain ⟨f,realizes⟩ := finish R P (by simp) big rows (by simpa only [Fintype.card_fin] using rm)
    (fun i => ⟨even i,cm i⟩) (by simpa only [show ℓ+2-1=ℓ+1 by omega] using walks)
  exact ⟨ListEdgeColoring.ofLineGraph f (fun x y h =>
    (realizes x _).mpr ⟨⟨s(x,y),h⟩,Sym2.mem_mk_left _ _,rfl⟩)⟩

end Conformability
