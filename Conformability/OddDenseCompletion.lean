import Conformability.AdmissibleOddCore
import Conformability.OddRobustPalette
import Conformability.DenseMatchingBounds
import Conformability.EvenRegular

namespace Conformability

open SimpleGraph Finset Overfull
open scoped Classical

/-- An admissible odd-order graph in the deficiency range of Lemma 5.4
has a total coloring as soon as its high-degree pairs have enough walks.
The threshold in D is independent of the vertex type. -/
theorem odd_total_of_robust_walks (b : ℝ) (hb : 0 < b) (ℓ : ℕ) (oddℓ : Odd ℓ) (len : 3 ≤ ℓ) :
    ∃ Q : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) (D : ℕ), Q ≤ D →
      Admissible G D → Odd (Fintype.card V) → (∀ v, G.degree v ≤ D) →
      Fintype.card V+1 ≤ 2*D → D+1+deficiency G D ≤ Fintype.card V →
      (∀ u v, D-G.degree u ≤ D.sqrt → D-G.degree v ≤ D.sqrt →
        b*(D : ℝ)^(ℓ-1) ≤ ((G.finsetWalkLength ℓ u v).card : ℝ)) →
      Nonempty (TotalColoring G (D+1)) := by
  classical
  obtain ⟨Q,finish⟩ := odd_robust_palette b hb ℓ oddℓ len
  refine ⟨Q,?_⟩
  intro V _ G D large adm odd cap order room walks
  obtain ⟨c,hc⟩ := odd_core_extremal_of_admissible G G adm
    ⟨Function.Embedding.refl _,fun {_ _} a => a⟩ cap odd room order
  obtain ⟨O,ho⟩ := exists_legal_omissions c hc.1 (fun _ hv => (mem_filter.mp hv).2)
  obtain ⟨B,_,_,f,hf⟩ := finish large odd cap order room (fun _ hv => (mem_filter.mp hv).2)
    (.inr (fun _ hv => mem_filter.mpr ⟨mem_univ _,hv⟩)) c hc O ho walks
  exact totalColoring_of_palette_extension (SimpleGraph.Copy.id G) c _ f hf
    (fun v hn => hn ((mem_augmented_class_iff ..).mpr (.inl rfl)))

/-- A fixed minimum-degree margin above half the order supplies the
length-three walks for every pair of vertices of an odd core. -/
theorem odd_dense_total (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ {n D : ℕ}, N ≤ n → Odd n →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], Admissible G D →
      (∀ v, G.degree v ≤ D) → n+1 ≤ 2*D → D+1+deficiency G D ≤ n →
      (∀ v, ((1/2+ε)*n : ℝ) ≤ G.degree v) → Nonempty (TotalColoring G (D+1)) := by
  classical
  obtain ⟨Q,finish⟩ := odd_total_of_robust_walks ε hε 3 (by decide) (by decide)
  refine ⟨2*Q,?_⟩
  intro n D large odd G dec adm cap order room dense
  have eqDec : dec = (fun u v => Classical.propDecidable (G.Adj u v)) := Subsingleton.elim _ _
  subst dec
  apply finish G D (by omega) adm (by simpa using odd) cap (by simpa using order) (by simpa using room)
  intro u v _ _
  have walks := @dense_three_walks (Fin n) _ (fun x y => Classical.propDecidable (x = y))
    G (fun x y => Classical.propDecidable (G.Adj x y)) ε hε.le
    (by simpa only [Fintype.card_fin] using dense) u v
  rw [Fintype.card_fin] at walks
  have dn : (D : ℝ) ≤ n := by exact_mod_cast (show D ≤ n by omega)
  have lower := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg D) dn 2) hε.le
  exact lower.trans walks

end Conformability
