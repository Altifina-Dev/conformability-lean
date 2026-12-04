import Conformability.Statements
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Logic.Equiv.Sum

/-! Cyclic completion when one shore is independent and the other induces a matching.
This includes the zero-missing-edge case of §6, Step 2. -/

namespace Conformability.MatchingShore

open SimpleGraph Finset

variable {X Y : Type*} {k : ℕ}

private def vertexLabel (a : X ↪ Fin (k+1)) : X ⊕ Y → Fin (k+2)
  | .inl x => (a x).castSucc
  | .inr _ => Fin.last (k+1)

private def entry (a : X ↪ Fin (k+1)) (b : Y ↪ Fin k) : X ⊕ Y → X ⊕ Y → Fin (k+2)
  | .inl x, .inr y | .inr y, .inl x => (a x + (b y).succ).castSucc
  | _, _ => Fin.last (k+1)

private theorem entry_symm (a : X ↪ Fin (k+1)) (b : Y ↪ Fin k) :
    ∀ x y, entry a b x y = entry a b y x := by rintro (x | x) (y | y) <;> rfl

/-- Give distinct vertex colors on the matching shore. The other shore and every internal
matching edge use the spare color. Nonzero cyclic shifts color all crossing edges. -/
def sumColoring (G : SimpleGraph (X ⊕ Y)) (a : X ↪ Fin (k+1)) (b : Y ↪ Fin k)
    (matching : ∀ x y z : X, G.Adj (.inl x) (.inl y) → G.Adj (.inl x) (.inl z) → y = z)
    (independent : ∀ x y : Y, ¬G.Adj (.inr x) (.inr y)) : TotalColoring G (k+2) := by
  let vc := Coloring.mk (G := G) (vertexLabel a) (by
    rintro (x | x) (y | y) h
    · exact fun eq => h.ne (congrArg Sum.inl (a.injective (Fin.castSucc_injective _ eq)))
    · exact Fin.castSucc_ne_last _
    · exact (Fin.castSucc_ne_last _).symm
    · exact (independent x y h).elim)
  let lab := Sym2.lift ⟨entry a b, entry_symm a b⟩
  have localInj (x y z : X ⊕ Y) (xy : G.Adj x y) (xz : G.Adj x z)
      (eq : entry a b x y = entry a b x z) : y = z := by
    rcases x with x | x <;> rcases y with y | y <;> rcases z with z | z
    · exact congrArg Sum.inl (matching x y z xy xz)
    · exact ((Fin.castSucc_ne_last _) eq.symm).elim
    · exact ((Fin.castSucc_ne_last _) eq).elim
    · exact congrArg Sum.inr (b.injective (Fin.succ_injective _
        (add_left_cancel (Fin.castSucc_injective _ eq))))
    · exact congrArg Sum.inl (a.injective (add_right_cancel (Fin.castSucc_injective _ eq)))
    · exact (independent x z xz).elim
    · exact (independent x y xy).elim
    · exact (independent x y xy).elim
  let ec := Coloring.mk (G := G.lineGraph) (fun e => lab e.val) (by
    intro e f adj eq
    obtain ⟨hne, x, xe, xf⟩ := lineGraph_adj_iff_exists.mp adj
    obtain ⟨y,ey⟩ := Sym2.mem_iff_exists.mp xe
    obtain ⟨z,fz⟩ := Sym2.mem_iff_exists.mp xf
    have xy : s(x,y) ∈ G.edgeSet := ey ▸ e.property
    have xz : s(x,z) ∈ G.edgeSet := fz ▸ f.property
    change lab e.val = lab f.val at eq
    rw [ey, fz] at eq
    have yz := localInj x y z xy xz eq
    exact hne (Subtype.ext (ey.trans (yz ▸ fz.symm))))
  refine ⟨vc, ec, ?_⟩
  intro e v hv
  obtain ⟨w,ew⟩ := Sym2.mem_iff_exists.mp hv
  have adj : s(v,w) ∈ G.edgeSet := ew ▸ e.property
  change vertexLabel a v ≠ lab e.val
  rw [ew]
  change vertexLabel a v ≠ entry a b v w
  rcases v with v | v <;> rcases w with w | w
  · exact Fin.castSucc_ne_last _
  · intro eq
    have h : a v + 0 = a v + (b w).succ := (add_zero _).trans (Fin.castSucc_injective _ eq)
    exact (Fin.succ_ne_zero _) (add_left_cancel h).symm
  · exact (Fin.castSucc_ne_last _).symm
  · exact (independent v w adj).elim

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Every graph with shores of size at most `D` and less than `D` has the
desired total coloring if the first shore induces a matching and the second is independent. -/
theorem of_partition (A : Finset V) {D : ℕ} (sizeA : A.card ≤ D) (sizeB : Aᶜ.card < D)
    (matching : ∀ x ∈ A, (G.neighborFinset x ∩ A).card ≤ 1)
    (independent : ∀ x ∉ A, ∀ y ∉ A, ¬G.Adj x y) : Nonempty (TotalColoring G (D+1)) := by
  classical
  cases D with
  | zero => omega
  | succ k =>
    let b := Equiv.sumCompl (fun v => v ∈ A)
    let H := G.comap b
    have nX : Fintype.card A ≤ k+1 := by simpa using sizeA
    have nY : Fintype.card {v // v ∉ A} ≤ k := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe]
      rw [card_compl] at sizeB
      omega
    let row := (Fintype.equivFin A).toEmbedding.trans (Fin.castLEEmb nX)
    let col := (Fintype.equivFin {v // v ∉ A}).toEmbedding.trans (Fin.castLEEmb nY)
    let C := sumColoring H row col (fun x y z xy xz => Subtype.ext
      (card_le_one.mp (matching x.val x.property) _
        (mem_inter.mpr ⟨(G.mem_neighborFinset x.val y.val).mpr xy,y.property⟩) _
        (mem_inter.mpr ⟨(G.mem_neighborFinset x.val z.val).mpr xz,z.property⟩)))
      (fun x y => independent x.val x.property y.val y.property)
    apply C.of_occurs
    refine ⟨b.symm.toEmbedding, ?_⟩
    intro x y xy
    change G.Adj (b (b.symm x)) (b (b.symm y))
    simpa using xy

/-- In the `m = 0` branch of §6 the degree cap forces the independent and matching
shores, so all internal edges allowed by the hypotheses are covered. -/
theorem complete_crossing_cut (A : Finset V) (D : ℕ) (sizeA : A.card = D)
    (sizeB : Aᶜ.card+1 = D) (cap : ∀ v, G.degree v ≤ D)
    (crossing : ∀ u ∈ A, ∀ v ∉ A, G.Adj u v) : Nonempty (TotalColoring G (D+1)) := by
  classical
  apply of_partition G A sizeA.le (by omega)
  · intro x hx
    have eq : G.neighborFinset x \ A = Aᶜ := by
      ext y
      simp only [mem_sdiff,mem_neighborFinset,mem_compl]
      exact ⟨And.right,fun hy => ⟨crossing x hx y hy,hy⟩⟩
    have n := card_sdiff_add_card_inter (G.neighborFinset x) A
    rw [eq, G.card_neighborFinset_eq_degree] at n
    have := cap x
    omega
  · intro x hx y hy edge
    have sub : A ⊆ G.neighborFinset x := fun a ha =>
      (G.mem_neighborFinset x a).mpr (crossing a ha x hx).symm
    have bound : (G.neighborFinset x).card ≤ A.card := by
      rw [G.card_neighborFinset_eq_degree,sizeA]
      exact cap x
    have eq := eq_of_subset_of_card_le sub bound
    exact hy (eq ▸ (G.mem_neighborFinset x y).mpr edge)

end Conformability.MatchingShore
