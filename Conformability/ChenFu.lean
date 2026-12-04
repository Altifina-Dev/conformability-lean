import Conformability.Statements
import Overfull.PaletteBounds

/-! The Chen–Fu obstruction in the necessity direction of Theorem 1.1. -/

namespace Conformability

open Finset Overfull

theorem subdividedClique_degree {D : ℕ} {a b : Fin (D + 1)} (hab : a ≠ b)
    (x : Fin (D + 1)) [DecidableRel (subdividedClique a b).Adj] :
    (subdividedClique a b).degree (some x) = D := by
  classical
  let w : Option (Fin (D + 1)) := if x = a then some b else if x = b then some a else none
  have hw : w ≠ some x := by
    by_cases ha : x = a <;> by_cases hb : x = b <;> simp [w, ha, hb] <;> grind
  have neighbors : (subdividedClique a b).neighborFinset (some x) =
      (univ.erase (some x)).erase w := by
    ext y
    rw [SimpleGraph.mem_neighborFinset]
    cases y with
    | none => by_cases ha : x = a <;> by_cases hb : x = b <;>
        simp [subdividedClique, w, ha, hb, Ne.symm hab]
    | some y =>
      by_cases ha : x = a <;> by_cases hb : x = b <;>
        simp [subdividedClique, w, ha, hb] <;> grind
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighbors,
    card_erase_of_mem (by simp [hw]), card_erase_of_mem (mem_univ _)]
  simp

/-- In the subdivided complete graph, an even maximum degree rules out a
total coloring from the palette of size one greater than that degree. -/
theorem TotalColoring.no_subdividedClique {D : ℕ} (hD : Even D)
    (a b : Fin (D + 1)) (hab : a ≠ b) :
    ¬ Nonempty (TotalColoring (subdividedClique a b) (D + 1)) := by
  classical
  rintro ⟨C⟩
  let H := subdividedClique a b
  let ea : H.edgeSet := ⟨s(none, some a), show H.Adj none (some a) from Or.inl rfl⟩
  let eb : H.edgeSet := ⟨s(none, some b), show H.Adj none (some b) from Or.inr rfl⟩
  have eab : ea ≠ eb := by
    intro h
    have h' : s(none, some a) = s(none, some b) := congrArg Subtype.val h
    simp [hab] at h'
  have colors_ne : C.edge ea ≠ C.edge eb := C.edge.valid
    (SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨eab, none, by simp [ea], by simp [eb]⟩)
  have vmiss (x : Fin (D + 1)) :
      missingColors H C.edge (some x) = {C.vertex (some x)} := by
    have hv : C.vertex (some x) ∈ missingColors H C.edge (some x) := by
      rw [mem_missingColors]
      rintro ⟨e, he⟩
      exact C.compatible ⟨e.val, e.property.1⟩ _ e.property.2 he.symm
    have hc : (missingColors H C.edge (some x)).card = 1 := by
      rw [card_missingColors, subdividedClique_degree hab x]
      omega
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hc
    rw [hy] at hv ⊢
    simp only [mem_singleton] at hv
    rw [hv]
  have absent (e : H.edgeSet) (endpt : Fin (D + 1)) (hend : endpt = a ∨ endpt = b)
      (h0 : none ∈ e.val) (he : some endpt ∈ e.val) (x : Fin (D + 1)) :
      C.vertex (some x) ≠ C.edge e := by
    intro hx
    have end_ne : C.vertex (some endpt) ≠ C.edge e := C.compatible e _ he
    have hxe : x ≠ endpt := fun h => end_ne (h ▸ hx)
    have unique (y : Fin (D + 1)) (hy : C.vertex (some y) = C.edge e) : y = x := by
      by_contra hyx
      have hye : y ≠ endpt := fun h => end_ne (h ▸ hy)
      have hadj : H.Adj (some y) (some x) := by
        change y ≠ x ∧ ¬ ((y = a ∧ x = b) ∨ (y = b ∧ x = a))
        rcases hend with rfl | rfl <;> tauto
      exact C.vertex.valid hadj (hy.trans hx.symm)
    have endpoints : PaletteBounds.endpoints C.edge (C.edge e) = univ.erase (some x) := by
      ext v
      rw [PaletteBounds.mem_endpoints]
      cases v with
      | none =>
        have hn : C.edge e ∉ missingColors H C.edge none := by
          rw [mem_missingColors]
          exact fun hn => hn ⟨⟨e.val, e.property, h0⟩, rfl⟩
        simpa using hn
      | some y =>
        rw [vmiss]
        simp only [mem_singleton, mem_erase, mem_univ, and_true]
        constructor
        · intro hn h
          have : y = x := Option.some.inj h
          subst y
          exact hn hx.symm
        · intro hn heq
          exact hn (congrArg some (unique _ heq.symm))
    have hcard := PaletteBounds.card_endpoints C.edge (C.edge e)
    rw [endpoints, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_option,
      Fintype.card_fin] at hcard
    rcases hD with ⟨k, hk⟩
    omega
  let originals : Finset (Fin (D + 1)) := univ.erase a
  let available : Finset (Fin (D + 1)) := (univ.erase (C.edge ea)).erase (C.edge eb)
  have fits (x : Fin (D + 1)) : C.vertex (some x) ∈ available := by
    simp [available, absent ea a (Or.inl rfl) (by simp [ea]) (by simp [ea]) x,
      absent eb b (Or.inr rfl) (by simp [eb]) (by simp [eb]) x]
  have injective : Set.InjOn (fun x => C.vertex (some x)) (↑originals) := by
    intro x hx y hy heq
    by_contra hxy
    have hxa : x ≠ a := (Finset.mem_erase.mp hx).1
    have hya : y ≠ a := (Finset.mem_erase.mp hy).1
    apply C.vertex.valid (show H.Adj (some x) (some y) from ⟨hxy, by tauto⟩) heq
  have bound : originals.card ≤ available.card := by
    apply Finset.card_le_card_of_injOn (f := fun x => C.vertex (some x))
    · exact fun x _ => fits x
    · exact injective
  simp [originals, available, colors_ne.symm] at bound
  have hpos : 0 < D := by
    by_contra! h
    have h₁ := a.isLt
    have h₂ := b.isLt
    exact hab (Fin.ext (by omega))
  omega

/-- The obstruction is excluded even when its host contains extra edges. -/
theorem TotalColoring.excludes_chenFu {V : Type*} {G : SimpleGraph V} {D : ℕ}
    (C : TotalColoring G (D + 1)) (hD : Even D) (a b : Fin (D + 1)) (hab : a ≠ b) :
    ¬ Occurs (subdividedClique a b) G :=
  fun h => TotalColoring.no_subdividedClique hD a b hab (C.of_occurs h)

end Conformability
