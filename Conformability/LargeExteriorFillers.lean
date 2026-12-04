import Conformability.MultiStarColoring

/-! Simultaneous high-vertex partners and the unused low matching of Corollary 3.11(2). -/

namespace Conformability

open Finset SimpleGraph
open scoped Classical

private theorem row_choice {A V : Type*} [Fintype A] (row : A → Finset V)
    (room : ∀ a, Fintype.card A ≤ (row a).card) : ∃ f : A ↪ V, ∀ a, f a ∈ row a := by
  classical
  have hall (T : Finset A) : T.card ≤ (T.biUnion row).card := by
    rcases T.eq_empty_or_nonempty with h | ⟨a,ha⟩
    · simp [h]
    · exact T.card_le_univ.trans ((room a).trans (card_le_card (subset_biUnion_of_mem row ha)))
  obtain ⟨f,inj,allowed⟩ := (all_card_le_biUnion_card_iff_existsInjective' row).mp hall
  exact ⟨⟨f,inj⟩,allowed⟩

/-- In a matching, each forbidden vertex can block at most one pair. -/
theorem matching_hit_indices {I V : Type*} [Fintype I] (ends : I × Bool ↪ V) (F : Finset V) :
    (univ.filter (fun i => ∃ b, ends (i,b) ∈ F)).card ≤ F.card := by
  classical
  let T := univ.filter (fun i => ∃ b, ends (i,b) ∈ F)
  choose side hside using (fun i : T => (mem_filter.mp i.property).2)
  let point (i : T) : F := ⟨ends (i.val,side i),hside i⟩
  have inject : Function.Injective point := fun i j h =>
    Subtype.ext (congrArg Prod.fst (ends.injective (congrArg Subtype.val h)))
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective point inject

/-- Every high exterior vertex receives a different permitted matching edge,
every high inner pair receives a different permitted low partner, and a
third matching remains for all remaining pairs. Permitted sets encode both
adjacency and forbidden incident colors. -/
theorem large_exterior_fillers {A B I V : Type*} [Fintype A] [Fintype B] [Fintype I]
    (ends : I × Bool ↪ V) (forbid : B → Finset V) (partners : A → Finset V) (m : ℕ)
    (outerRoom : ∀ b, (forbid b).card+Fintype.card B ≤ Fintype.card I)
    (innerRoom : ∀ a, Fintype.card A+2*Fintype.card B ≤ (partners a).card)
    (reserve : m+Fintype.card A+2*Fintype.card B ≤ Fintype.card I) :
    ∃ (e : B ↪ I) (p : A ↪ V) (s : Fin m ↪ I),
      (∀ b d, ends (e b,d) ∉ forbid b) ∧ (∀ a, p a ∈ partners a) ∧
      (∀ a b d, p a ≠ ends (e b,d)) ∧ (∀ i b, s i ≠ e b) ∧
      ∀ a i d, p a ≠ ends (s i,d) := by
  classical
  let hit (F : Finset V) := univ.filter (fun i => ∃ d, ends (i,d) ∈ F)
  obtain ⟨e,good⟩ := row_choice (fun b => (hit (forbid b))ᶜ) (fun b => by
    rw [card_compl]
    have := outerRoom b
    have h : (hit (forbid b)).card ≤ (forbid b).card := matching_hit_indices ends _
    omega)
  let used := (univ : Finset (B × Bool)).image (fun x => ends (e x.1,x.2))
  have few : used.card ≤ 2*Fintype.card B := by
    have h := card_image_le (s := (univ : Finset (B × Bool))) (f := fun x => ends (e x.1,x.2))
    simpa [used,Nat.mul_comm] using h
  have member (b : B) (d : Bool) : ends (e b,d) ∈ used := mem_image.mpr ⟨(b,d),mem_univ _,rfl⟩
  obtain ⟨p,hp⟩ := row_choice (fun a => partners a \ used) (fun a => by
    have need := innerRoom a
    have cover := card_le_card (show partners a ⊆ partners a \ used ∪ used by
      intro v hv; by_cases h : v ∈ used
      · exact mem_union_right _ h
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hv,h⟩))
    have sum := card_union_le (partners a \ used) used
    omega)
  let fixed := used ∪ univ.map p
  have total : fixed.card ≤ 2*Fintype.card B+Fintype.card A := by
    have bound := card_union_le used (univ.map p)
    simpa only [card_map,card_univ] using bound.trans (Nat.add_le_add_right few _)
  have rem : m ≤ (hit fixed)ᶜ.card := by
    rw [card_compl]
    have h : (hit fixed).card ≤ fixed.card := matching_hit_indices ends fixed
    omega
  obtain ⟨s,hs⟩ := row_choice (fun _ : Fin m => (hit fixed)ᶜ) (by simpa using fun _ : Fin m => rem)
  have avail {i} (hi : i ∉ hit fixed) (d : Bool) : ends (i,d) ∉ fixed :=
    fun h => hi (mem_filter.mpr ⟨mem_univ _,d,h⟩)
  refine ⟨e,p,s,fun b d h => (mem_compl.mp (good b)) (mem_filter.mpr ⟨mem_univ _,d,h⟩),
    fun a => (mem_sdiff.mp (hp a)).1,fun a b d eq => (mem_sdiff.mp (hp a)).2 (eq ▸ member b d),?_,?_⟩
  · intro i b eq
    exact avail (mem_compl.mp (hs i)) false (mem_union_left _ (eq ▸ member b false))
  · intro a i d eq
    exact avail (mem_compl.mp (hs i)) d (mem_union_right _ (eq ▸ mem_map.mpr ⟨a,mem_univ _,rfl⟩))

end Conformability
