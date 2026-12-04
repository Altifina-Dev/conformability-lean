import Conformability.BoundaryGroupSize
import Mathlib.Data.Fintype.Sum
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-! Completing a prescribed family of independent pairs by the singleton positions. -/

namespace Conformability

open Finset SimpleGraph
open scoped Classical

/-- Every prescribed pair uses both positions. The remaining singleton
positions extend the ones already occupied by high colors. -/
theorem place_boundary_groups {V C : Type*} [Fintype V] [Fintype C] [Nonempty V]
    (J : SimpleGraph V) (P : Finset C) (sing : Finset ↥Pᶜ)
    (pairs : ↥P × Bool ↪ V) (fixed : ↥sing ↪ V)
    (apart : ∀ i x, pairs i ≠ fixed x)
    (indep : ∀ i, ¬J.Adj (pairs (i,false)) (pairs (i,true)))
    (size : Fintype.card V = Fintype.card C+P.card) :
    ∃ c : J.Coloring C, (∀ i d, c (pairs (i,d)) = i.val) ∧
      (∀ s : sing, c (fixed s) = s.val.val) ∧
      (∀ i : P, ∀ v, c v = i.val → v=pairs (i,false) ∨ v=pairs (i,true)) ∧
      ∀ i, boundaryGroupSize (fun v => c v) i = if i ∈ P then 2 else 1 := by
  classical
  let T := (↥P × Bool) ⊕ ↥Pᶜ
  let keep (s : T) : Prop := match s with
    | .inl _ => True
    | .inr x => x ∈ sing
  let part := univ.filter keep
  let put (s : T) : V := match s with
    | .inl p => pairs p
    | .inr x => if h : x ∈ sing then fixed ⟨x,h⟩ else Classical.arbitrary V
  have room : Fintype.card T = (univ : Finset V).card := by
    simp only [T,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_coe,card_compl,card_univ]
    have := P.card_le_univ
    omega
  have inj : Set.InjOn put (part : Set T) := by
    rintro (p|s) hp (q|t) hq eq
    · exact congrArg Sum.inl (pairs.injective eq)
    · have h : t ∈ sing := (mem_filter.mp hq).2
      exact False.elim (apart p ⟨t,h⟩ (by simpa [put,h] using eq))
    · have h : s ∈ sing := (mem_filter.mp hp).2
      exact False.elim (apart q ⟨s,h⟩ (by simpa [put,h] using eq.symm))
    · have h : s ∈ sing := (mem_filter.mp hp).2
      have h' : t ∈ sing := (mem_filter.mp hq).2
      have eq' : (⟨s,h⟩ : sing)=⟨t,h'⟩ := fixed.injective (by simpa [put,h,h'] using eq)
      exact congrArg Sum.inr (congrArg Subtype.val eq')
  obtain ⟨raw,agree⟩ := exists_equiv_extend_of_card_eq room (subset_univ (part.image put)) inj
  let project : ↥(univ : Finset V) ≃ V := ⟨Subtype.val,fun x => ⟨x,mem_univ _⟩,fun _ => rfl,fun _ => rfl⟩
  let e : T ≃ V := raw.trans project
  have pairPos (p : ↥P × Bool) : e (.inl p) = pairs p := agree (.inl p) (mem_filter.mpr ⟨mem_univ _,trivial⟩)
  have singlePos (s : sing) : e (.inr s.val) = fixed s := by
    change (raw (.inr s.val)).val = fixed s
    simpa [put,s.property] using agree (.inr s.val) (mem_filter.mpr ⟨mem_univ _,s.property⟩)
  let name (a : T) : C := Sum.elim (fun p => p.1.val) Subtype.val a
  have same {x y : T} (eq : name x = name y) (neq : x ≠ y) : ¬J.Adj (e x) (e y) := by
    rcases x with ⟨p,d⟩ | s <;> rcases y with ⟨q,b⟩ | w
    · have pq : p=q := Subtype.ext eq
      subst q
      cases d <;> cases b <;> first | exact False.elim (neq rfl) | simpa [pairPos] using indep p | simpa [pairPos,J.adj_comm] using indep p
    · change p.val=w.val at eq
      exact False.elim ((mem_compl.mp w.property) (eq ▸ p.property))
    · change s.val=q.val at eq
      exact False.elim ((mem_compl.mp s.property) (eq.symm ▸ q.property))
    · exact False.elim (neq (congrArg Sum.inr (Subtype.ext eq)))
  let c : J.Coloring C := ⟨fun v => name (e.symm v),by
    intro x y adj eq
    have := same eq (fun h => adj.ne (e.symm.injective h))
    exact this (by simpa using adj)⟩
  have value (a : T) : c (e a) = name a := by change name (e.symm (e a)) = _; rw [e.symm_apply_apply]
  have nf (i : P) (d : Bool) : c (pairs (i,d)) = i.val := by rw [← pairPos]; exact value _
  have sf (i : ↥Pᶜ) : c (e (.inr i)) = i.val := value _
  have pgroup (i : P) (v) (hv : c v=i.val) : v=pairs (i,false) ∨ v=pairs (i,true) := by
    obtain ⟨p,rfl⟩ := e.surjective v
    rcases p with ⟨a,d⟩ | z
    · have eq : a=i := Subtype.ext ((value _).symm.trans hv)
      subst a
      cases d <;> simp [pairPos]
    · exact False.elim ((mem_compl.mp z.property) (((sf z).symm.trans hv).symm ▸ i.property))
  refine ⟨c,nf,fun s => by rw [← singlePos]; exact sf _,pgroup,fun i => ?_⟩
  by_cases inside : i ∈ P
  · let f : P := ⟨i,inside⟩
    have fibers : univ.filter (fun v => c v=i) = {pairs (f,false),pairs (f,true)} := by
      ext v
      simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
      exact ⟨pgroup f v,fun h => h.elim (fun hv => hv ▸ nf f false) (fun hv => hv ▸ nf f true)⟩
    have ne : pairs (f,false) ≠ pairs (f,true) := pairs.injective.ne (by simp)
    simp [boundaryGroupSize,fibers,inside,ne]
  · let z : ↥Pᶜ := ⟨i,mem_compl.mpr inside⟩
    have fibers : univ.filter (fun v => c v=i) = {e (.inr z)} := by
      ext v
      simp only [mem_filter,mem_univ,true_and,mem_singleton]
      constructor
      · intro hv
        obtain ⟨p,rfl⟩ := e.surjective v
        rcases p with ⟨a,d⟩ | s
        · exact False.elim (inside (((value _).symm.trans hv) ▸ a.property))
        · exact congrArg e (congrArg Sum.inr (Subtype.ext ((sf s).symm.trans hv)))
      · intro hv; exact hv ▸ sf z
    simp [boundaryGroupSize,fibers,inside]

end Conformability
