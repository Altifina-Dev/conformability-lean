import Conformability.PlaceBoundaryGroups
import Conformability.LargeExteriorFillers
import Mathlib.Combinatorics.SimpleGraph.Sum

/-! Independent prescribed pairs, singleton labels, and genuine empty groups on a shore. -/

namespace Conformability

open SimpleGraph Finset
open scoped Classical
open private row_choice from Conformability.LargeExteriorFillers

/-- Assign the prescribed rare names to distinct independent pairs from
the given larger matching, respecting every incident label prohibition. -/
theorem choose_rare_pairs {K V C : Type*} [Fintype K] [Fintype V] (ends : K × Bool ↪ V)
    (P : Finset C) (ban : V → Finset C)
    (room : ∀ i ∈ P, P.card+(univ.filter (fun v => i ∈ ban v)).card ≤ Fintype.card K) :
    ∃ choice : ↥P ↪ K, ∀ i : P, ∀ d, i.val ∉ ban (ends (choice i,d)) := by
  classical
  let bad (i : P) := univ.filter (fun v => i.val ∈ ban v)
  let hit (i : P) := univ.filter (fun k : K => ∃ d, ends (k,d) ∈ bad i)
  obtain ⟨pick,keep⟩ := row_choice (fun i => (hit i)ᶜ) (by
    intro i
    have bd : (hit i).card ≤ (bad i).card := matching_hit_indices ends _
    have space : P.card+(bad i).card ≤ Fintype.card K := room _ i.property
    rw [card_compl,Fintype.card_coe]
    omega)
  refine ⟨pick,fun i d h => (mem_compl.mp (keep i)) (mem_filter.mpr ⟨mem_univ _,d,?_⟩)⟩
  exact mem_filter.mpr ⟨mem_univ _,h⟩

private theorem group_sum_size {X Y C : Type*} [Fintype X] [Fintype Y] (c : X ⊕ Y → C) (i : C) :
    boundaryGroupSize c i = boundaryGroupSize (fun x => c (.inl x)) i + boundaryGroupSize (fun y => c (.inr y)) i := by
  classical
  simp only [boundaryGroupSize,card_filter,Fintype.sum_sum_type]

private theorem dummy_size {C : Type*} (Z : Finset C) (i : C) :
    boundaryGroupSize (fun z : Z => z.val) i = if i ∈ Z then 1 else 0 := by
  classical
  by_cases zi : i ∈ Z
  · have eq : univ.filter (fun z : Z => z.val=i) = {⟨i,zi⟩} := by ext z; simp [Subtype.ext_iff]
    rw [boundaryGroupSize,eq,card_singleton,ite_eq_left zi]
  · have eq : univ.filter (fun z : Z => z.val=i) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz; exact zi ((mem_filter.mp hz).2 ▸ z.property)
    rw [boundaryGroupSize,eq,card_empty,ite_eq_right zi]

/-- Every indicated pair occupies exactly its two assigned vertices, every
empty name occupies none, and all other names are singletons. -/
theorem shore_groups_from_pairs {V C : Type*} [Fintype V] [Fintype C] [Nonempty V] (J : SimpleGraph V)
    (P Z : Finset C) (dis : Disjoint P Z) (ends : ↥P × Bool ↪ V)
    (indep : ∀ i, ¬J.Adj (ends (i,false)) (ends (i,true))) (size : Fintype.card V+Z.card = Fintype.card C+P.card) :
    ∃ c : J.Coloring C, (∀ i d, c (ends (i,d))=i.val) ∧
      (∀ i : P, ∀ v, c v=i.val → v=ends (i,false) ∨ v=ends (i,true)) ∧
      ∀ i, boundaryGroupSize (fun v => c v) i=if i ∈ P then 2 else if i ∈ Z then 0 else 1 := by
  classical
  let K := J ⊕g (⊥ : SimpleGraph ↥Z)
  let sing := univ.filter (fun i : ↥Pᶜ => i.val ∈ Z)
  let E := ends.trans (Function.Embedding.inl : V ↪ V ⊕ ↥Z)
  let dummy (s : sing) : Z := ⟨s.val.val,(mem_filter.mp s.property).2⟩
  let F : ↥sing ↪ V ⊕ ↥Z := ⟨fun s => .inr (dummy s),fun x y h => by
    have same : dummy x=dummy y := Sum.inr.inj h
    exact Subtype.ext (Subtype.ext (congrArg (fun z : Z => z.val) same))⟩
  obtain ⟨d,pair,one,only,sz⟩ := place_boundary_groups K P sing E F (fun _ _ => Sum.inl_ne_inr)
    (fun i h => indep i (by simpa [K,E] using h)) (by simpa using size)
  let c : J.Coloring C := ⟨fun v => d (.inl v),fun {_ _} h => d.valid (show K.Adj (.inl _) (.inl _) by simpa [K] using h)⟩
  have name (z : Z) : d (.inr z)=z.val := by
    have nz : z.val ∉ P := fun h => disjoint_left.mp dis h z.property
    let i : sing := ⟨⟨z.val,mem_compl.mpr nz⟩,mem_filter.mpr ⟨mem_univ _,z.property⟩⟩
    exact one i
  refine ⟨c,pair,fun i v hv => (only i (.inl v) hv).imp Sum.inl.inj Sum.inl.inj,fun i => ?_⟩
  have sum := group_sum_size (fun v => d v) i
  have same : (fun z : Z => d (.inr z)) = (fun z : Z => z.val) := funext name
  rw [same,dummy_size,sz] at sum
  change boundaryGroupSize (fun v : V => d (.inl v)) i = _
  by_cases ip : i ∈ P <;> by_cases iz : i ∈ Z
  · exact False.elim (disjoint_left.mp dis ip iz)
  all_goals simp only [ip,iz,ite_true,ite_false] at sum ⊢; omega

end Conformability
