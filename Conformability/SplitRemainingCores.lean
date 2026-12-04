import Conformability.RemainingBoundaryRequests
import Conformability.FinishCorePalettes
import Conformability.CoreBoundaryMove

namespace Conformability.CrossingSelection
open SimpleGraph Finset
open scoped Classical

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C] [Nonempty C] {G : SimpleGraph V} [dr : DecidableRel G.Adj]

/-- At the final switching stage the uncolored graph consists precisely
of the two disjoint induced cores. Exactness then forces every outside
palette to be empty and the global even request count splits by shores. -/
theorem split_remaining_cores (Q : PartialTotalColoring G C) (P : V → Finset C)
    (A B : Finset V) (ab : Disjoint A B)
    (rows : ∀ v, (P v).card=G.degree v) (even : ∀ i, Even ((univ.filter (fun v => i∈P v)).card))
    (avoid : ∀ v i, i∈P v → Q.vertex v≠i) (safe : ∀ e v i, Q.edge e=some i → v∈e.val → i∈P v)
    (missing : ∀ e, Q.edge e=none ↔ internal A e ∨ internal B e) :
    (∀ a : A, (afterBoundary P Q a.val).card=(G.induce (A : Set V)).degree a) ∧
    (∀ b : B, (afterBoundary P Q b.val).card=(G.induce (B : Set V)).degree b) ∧
    (∀ v∉A∪B, afterBoundary P Q v=∅) ∧
    ∀ i, Even ((univ.filter (fun a : A => i∈afterBoundary P Q a.val)).card+
      (univ.filter (fun b : B => i∈afterBoundary P Q b.val)).card) := by
  classical
  have standard : dr=Classical.decRel G.Adj := Subsingleton.elim _ _
  subst dr
  obtain ⟨counts,allEven⟩ := remaining_boundary_requests Q P rows even avoid safe
  let H := uncoloredGraph Q
  have adj (x y : V) : H.Adj x y ↔ G.Adj x y ∧ ((x∈A ∧ y∈A) ∨ (x∈B ∧ y∈B)) := by
    constructor
    · rintro ⟨xy,empty⟩
      let e : G.edgeSet := ⟨s(x,y),xy⟩
      have n : Q.edge e=none := Option.not_isSome_iff_eq_none.mp (fun h => empty ⟨xy,h⟩)
      have ends (S : Finset V) (inside : internal S e) : x∈S ∧ y∈S :=
        ⟨inside x (Sym2.mem_mk_left _ _),inside y (Sym2.mem_mk_right _ _)⟩
      exact ⟨xy,((missing e).mp n).imp (ends A) (ends B)⟩
    · rintro ⟨xy,inside⟩
      let e : G.edgeSet := ⟨s(x,y),xy⟩
      have enter (S : Finset V) (hs : x∈S ∧ y∈S) : internal S e :=
        fun v hv => (Sym2.mem_iff.mp hv).elim (fun h => h ▸ hs.1) (fun h => h ▸ hs.2)
      have n := (missing e).mpr (inside.imp (enter A) (enter B))
      refine ⟨xy,?_⟩
      rintro ⟨_,bad⟩
      change (Q.edge e).isSome at bad
      rw [n] at bad
      contradiction
  have shore (S : Finset V) (x : S) (h : ∀ y, H.Adj x.val y ↔ G.Adj x.val y ∧ y∈S) :
      (afterBoundary P Q x.val).card=(G.induce (S : Set V)).degree x := by
    have eq : H.neighborFinset x.val=S.filter (G.Adj x.val) := by
      ext y;simp [h,and_comm]
    rw [counts,degreeInto_induce]
    change H.degree x.val=(S.filter (G.Adj x.val)).card
    rw [←card_neighborFinset_eq_degree,eq]
  have empty (v : V) (out : v∉A∪B) : afterBoundary P Q v=∅ := by
    have off : H.neighborFinset v=∅ := eq_empty_iff_forall_notMem.mpr (fun x hx =>
      ((adj _ _).mp ((H.mem_neighborFinset _ _).mp hx)).2.elim
        (fun h => out (mem_union_left _ h.1)) (fun h => out (mem_union_right _ h.1)))
    apply card_eq_zero.mp
    rw [counts];change H.degree v=0;rw [←card_neighborFinset_eq_degree,off,card_empty]
  have ca (a : A) := shore A a (fun y => by
    rw [adj]
    have ha := a.property
    have hb : a.val∉B := Finset.disjoint_left.mp ab ha
    simp [ha,hb])
  have cb (b : B) := shore B b (fun y => by
    rw [adj]
    have hb := b.property
    have ha : b.val∉A := fun h => Finset.disjoint_left.mp ab h hb
    simp [ha,hb])
  refine ⟨ca,cb,empty,?_⟩
  intro i
  let inCore (S : Finset V) := S.filter (fun v => i∈afterBoundary P Q v)
  have size (S : Finset V) : (univ.filter (fun v : S => i∈afterBoundary P Q v.val)).card=(inCore S).card := by
    apply card_bij (fun v _ => v.val)
    · intro v hv;exact mem_filter.mpr ⟨v.property,(mem_filter.mp hv).2⟩
    · intro _ _ _ _ eq;exact Subtype.ext eq
    · intro v hv;exact ⟨⟨v,(mem_filter.mp hv).1⟩,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2⟩,rfl⟩
  have eq : univ.filter (fun v => i∈afterBoundary P Q v)=inCore A∪inCore B := by
    ext v
    by_cases inA : v∈A
    · simp [inCore,inA]
    by_cases inB : v∈B
    · simp [inCore,inB]
    · have off := empty v (by simp [inA,inB])
      simp [inCore,inA,inB,off]
  have e := allEven i
  rw [eq,card_union_of_disjoint (ab.mono (filter_subset ..) (filter_subset ..))] at e
  rw [size,size]
  exact e
end Conformability.CrossingSelection
