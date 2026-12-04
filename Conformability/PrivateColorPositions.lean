import Conformability.PrivateRowReservation
import Conformability.CappedListColoring
import Conformability.BoundaryPaletteCounts

/-! Coloring labeled private incidences, with exact row sizes and color frequencies. -/

namespace Conformability

open SimpleGraph Finset
open scoped Classical

abbrev PrivatePositions {V : Type*} (d : V → ℕ) := Σ v, Fin (d v)

def privateConflicts {V : Type*} (d : V → ℕ) : SimpleGraph (PrivatePositions d) where
  Adj x y := x ≠ y ∧ x.1=y.1
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem private_position_count {V : Type*} [Fintype V] (d : V → ℕ) :
    Fintype.card (PrivatePositions d)=∑ v, d v := by
  simp [PrivatePositions,Fintype.card_sigma]

theorem private_row_count {V : Type*} [Fintype V] (d : V → ℕ) (v : V) :
    (univ.filter (fun e : PrivatePositions d => e.1=v)).card = d v := by
  classical
  let f : Fin (d v) ↪ PrivatePositions d := ⟨fun i => ⟨v,i⟩,fun i j h => by simpa using h⟩
  have eq : univ.filter (fun e : PrivatePositions d => e.1=v) = univ.map f := by
    ext e
    rcases e with ⟨x,n⟩
    constructor
    · intro h
      have ex : x=v := (mem_filter.mp h).2
      subst x
      exact mem_map.mpr ⟨n,mem_univ _,rfl⟩
    · intro h
      obtain ⟨j,_,eq⟩ := mem_map.mp h
      exact mem_filter.mpr ⟨mem_univ _,(congrArg Sigma.fst eq).symm⟩
  rw [eq,card_map,card_univ,Fintype.card_fin]

theorem private_conflict_degree {V : Type*} [Fintype V] (d : V → ℕ) (e : PrivatePositions d) :
    (privateConflicts d).degree e ≤ d e.1 := by
  classical
  rw [← private_row_count d e.1]
  apply card_le_card
  intro f hf
  exact mem_filter.mpr ⟨mem_univ _,((privateConflicts d).mem_neighborFinset e f |>.mp hf).2.symm⟩

private theorem private_own {V C : Type*} {d : V → ℕ} (f : (privateConflicts d).Coloring C)
    (e g : PrivatePositions d) (row : e.1=g.1) (col : f e=f g) : e=g := by
  by_contra h
  exact f.valid (show (privateConflicts d).Adj e g from ⟨h,row⟩) col

/-- Deleting the labels on a proper coloring of the private edges loses the
prescribed number of colors at each vertex and exactly the assigned frequency
from the occurrence count of each label. -/
theorem remove_private_colors {V C : Type*} [Fintype V] [Fintype C] (P : V → Finset C)
    (d : V → ℕ) (f : (privateConflicts d).Coloring C) (ok : ∀ e, f e ∈ P e.1) :
    ∃ Q : V → Finset C, (∀ v, Q v ⊆ P v) ∧ (∀ v, (Q v).card+d v=(P v).card) ∧
      ∀ i, (univ.filter (fun v => i ∈ Q v)).card + (requestClass (fun e => f e) i).card =
        (univ.filter (fun v => i ∈ P v)).card := by
  classical
  let taken (v : V) := boundaryIncidences (fun e : PrivatePositions d => e.1) (fun e => f e) v
  have mem v i : i ∈ taken v ↔ ∃ e : PrivatePositions d, e.1=v ∧ f e=i := by simp [taken,boundaryIncidences]
  have sub (v) : taken v ⊆ P v := by
    intro i hi; obtain ⟨e,he,rfl⟩ := (mem v i).mp hi
    exact he ▸ ok e
  have size (v) : (taken v).card=d v := by
    change ((univ.filter (fun e : PrivatePositions d => e.1=v)).image (fun e => f e)).card=_
    rw [card_image_of_injOn (fun e he g hg col => private_own f e g ((mem_filter.mp he).2.trans (mem_filter.mp hg).2.symm) col)]
    exact private_row_count d v
  let Q (v : V) := P v \ taken v
  refine ⟨Q,fun _ => sdiff_subset,fun v => (size v) ▸ card_sdiff_add_card_eq_card (sub v),?_⟩
  intro i
  let T := univ.filter (fun v => i ∈ taken v)
  have fsize : T.card=(requestClass (fun e => f e) i).card := by
    have eq : T = (requestClass (fun e => f e) i).image Sigma.fst := by
      ext v; simp [T,mem,and_comm]
    rw [eq]
    exact card_image_of_injOn (fun e he g hg h => private_own f e g h ((mem_filter.mp he).2.trans (mem_filter.mp hg).2.symm))
  let C₀ := univ.filter (fun v => i ∈ P v)
  have below : T ⊆ C₀ := by intro v hv; exact mem_filter.mpr ⟨mem_univ _,sub v (mem_filter.mp hv).2⟩
  have eq : univ.filter (fun v => i ∈ Q v) = C₀ \ T := by ext v; simp [C₀,T,Q]
  rw [eq,← fsize]
  exact card_sdiff_add_card_eq_card below

end Conformability
