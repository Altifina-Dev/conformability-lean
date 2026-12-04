import Conformability.SmallCutStarData
import Conformability.SmallCutLayerCounts
import Conformability.SmallCutGluing

/-! Gluing all incomplete crossing stars and the remaining complete rectangular table. -/

namespace Conformability.BipartiteAuxiliary

open Finset SimpleGraph Overfull Overfull.PaletteBounds
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem remaining_request_avoids {I A C : Type*} [Fintype I] [Fintype C]
    (N : I → Finset A) (P : I → Finset C) (B : A → Finset C) (f : ∀ i,N i ≃ P i) (a : A) (c : C)
    (req : c ∈ lastRequests N P B f a) : c ∉ B a ∧ ¬starHit N P f a c := by
  simpa [lastRequests] using req

set_option maxHeartbeats 850000 in
/-- The incomplete-star assignments and the table use the same physical
colors. Joining their crossing labels with the two internal families gives
a total coloring of every vertex and edge of the original graph. -/
theorem finish_small_cut_table (A : Finset V) (D m : ℕ) (p : SmallFamilies G A D m) (md : m≤D)
    (f : ∀ t : BadStars G A, starNeighbors G A t.val ≃ p.available t)
    (safe : ∀ t (a : starNeighbors G A t.val), (f t a).val ∉ p.atA a.val)
    (distinct : ∀ t v (a : starNeighbors G A t.val) (b : starNeighbors G A v.val),
      t≠v → a.val=b.val → (f t a).val ≠ (f v b).val)
    (tab : A → ↥(Aᶜ \ BadStars G A) → Fin (m+1) ⊕ Fin (D-m))
    (extra : ↥(Aᶜ \ BadStars G A) → Fin (m+1))
    (row : ∀ a, Function.Injective (tab a)) (col : ∀ y, Function.Injective (fun a => tab a y))
    (request : ∀ a y, tab a y ∈ lastRequests (fun t : BadStars G A => starNeighbors G A t.val) p.available p.atA f a)
    (avoid : ∀ a y, tab a y≠Sum.inl (extra y))
    (blank : ∀ y : ↥(Aᶜ \ BadStars G A), occupiedSecond G A D (D-m) p.second ⟨y.val,(mem_sdiff.mp y.property).1⟩=∅)
    (full : ∀ y : ↥(Aᶜ \ BadStars G A), G.neighborFinset y.val=A) :
    Nonempty (TotalColoring G (D+1)) := by
  classical
  let T := BadStars G A
  let Y := Aᶜ \ T
  let B := ↥(Aᶜ : Finset V)
  let get (b : B) (h : b.val ∉ T) : Y := ⟨b.val,mem_sdiff.mpr ⟨b.property,h⟩⟩
  let name (b : B) := if h : b.val ∈ T then p.names ⟨b.val,h⟩ else extra (get b h)
  let pos (t : T) (a : A) (h : G.Adj a.val t.val) : starNeighbors G A t.val :=
    ⟨a,mem_filter.mpr ⟨mem_univ _,h.symm⟩⟩
  let paint (a : A) (b : B) (h : G.Adj a.val b.val) :=
    if ht : b.val ∈ T then (f ⟨b.val,ht⟩ (pos ⟨b.val,ht⟩ a h)).val else tab a (get b ht)
  have noHit (a : A) (y : Y) (t : T) (h : G.Adj a.val t.val) : (f t (pos t a h)).val ≠ tab a y := by
    intro eq
    exact (remaining_request_avoids _ _ _ _ _ _ (request a y)).2 ⟨t,(pos t a h).property,eq⟩
  have inT (b d : B) (ad : G.Adj b.val d.val) : b.val ∈ T := by
    by_contra off
    have mem := (G.mem_neighborFinset b.val d.val).mpr ad
    rw [show G.neighborFinset b.val=A from full (get b off)] at mem
    exact (mem_compl.mp d.property) mem
  refine glue_small_cut_colors G A D (m+1) (D-m) (by omega) p.first p.second p.left name ?_ paint ?_ ?_ ?_ ?_
  · intro b d ad eq
    have bt := inT b d ad
    have dt := inT d b ad.symm
    have same := p.names.injective (show p.names ⟨b.val,bt⟩=p.names ⟨d.val,dt⟩ by simpa [name,bt,dt] using eq)
    exact ad.ne (congrArg (fun t : T => t.val) same)
  · intro a b d ab ad eq
    by_cases bt : b.val ∈ T <;> by_cases dt : d.val ∈ T
    · by_contra ne
      have diff : (⟨b.val,bt⟩ : T)≠⟨d.val,dt⟩ := fun same => ne (Subtype.ext (congrArg (fun z : T => z.val) same))
      exact distinct ⟨_,bt⟩ ⟨_,dt⟩ _ _ diff rfl (by simpa [paint,bt,dt] using eq)
    · exact False.elim (noHit a (get d dt) ⟨_,bt⟩ ab (by simpa [paint,bt,dt] using eq))
    · exact False.elim (noHit a (get b bt) ⟨_,dt⟩ ad (by simpa [paint,bt,dt] using eq.symm))
    · have same := row a (show tab a (get b bt)=tab a (get d dt) by simpa [paint,bt,dt] using eq)
      exact Subtype.ext (congrArg (fun z : Y => z.val) same)
  · intro a b d ad bd eq
    by_cases dt : d.val ∈ T
    · let t : T := ⟨d.val,dt⟩
      have same : f t (pos t a ad)=f t (pos t b bd) := Subtype.ext (by simpa [paint,dt,t] using eq)
      exact congrArg (fun z : starNeighbors G A t.val => z.val) ((f t).injective same)
    · exact col (get d dt) (by simpa [paint,dt] using eq)
  · intro a b ab
    by_cases ht : b.val ∈ T
    · simpa only [paint,dite_eq_left ht,pos,SmallFamilies.atA] using safe ⟨b.val,ht⟩ (pos ⟨b.val,ht⟩ a ab)
    · have free := (remaining_request_avoids _ _ _ _ _ _ (request a (get b ht))).1
      simpa only [paint,dite_eq_right ht,SmallFamilies.atA] using free
  · intro a b ab
    by_cases ht : b.val ∈ T
    · let t : T := ⟨b.val,ht⟩
      have allowed := mem_compl.mp (f t (pos t a ab)).property
      simpa [paint,name,ht,t,badInB] using allowed
    · let y := get b ht
      have no : occupiedSecond G A D (D-m) p.second b=∅ := blank y
      simp only [paint,name,dite_eq_right ht,no]
      rcases eqc : tab a (get b ht) with i|j
      · simpa only [inl_mem_disjSum,mem_singleton] using (fun eq : i=extra (get b ht) => avoid a _ (eqc.trans (congrArg Sum.inl eq)))
      · simp

end Conformability.BipartiteAuxiliary
