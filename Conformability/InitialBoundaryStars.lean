import Conformability.RemainingBoundaryRequests

namespace Conformability.CrossingSelection
open SimpleGraph Finset
open scoped Classical

variable {V C : Type*} [Fintype V] {G K : SimpleGraph V} {P : V → Finset C}

/-- Place a genuine initial star or boundary coloring on its original edges.
Every residual list computed in the graph agrees with its declared free list. -/
theorem partial_of_colored_subgraph (le : K≤G) (c : G.Coloring C) (p : ListEdgeColoring K P)
    (avoid : ∀ v i, i∈P v → c v≠i) :
    ∃ Q : PartialTotalColoring G C, Q.vertex=c ∧
      (∀ e : G.edgeSet, Q.edge e=none ↔ e.val∉K.edgeSet) ∧
      (∀ x y (h : K.Adj x y), Q.edge ⟨s(x,y),le h⟩=some (p.label x y)) ∧
      (∀ e v i, Q.edge e=some i → v∈e.val → i∈P v) ∧
      ∀ v, afterBoundary P Q v=p.free v := by
  classical
  let color : Sym2 V → C := Sym2.lift ⟨p.label,p.symm⟩
  let paint (e : G.edgeSet) : Option C := if e.val∈K.edgeSet then some (color e.val) else none
  have filled {e : G.edgeSet} {i : C} (h : paint e=some i) : e.val∈K.edgeSet ∧ color e.val=i := by
    by_cases inK : e.val∈K.edgeSet
    · exact ⟨inK,by simpa only [paint,ite_eq_left inK,Option.some.injEq] using h⟩
    · simp [paint,inK] at h
  have label {e : G.edgeSet} {v w : V} {i : C} (pair : e.val=s(v,w)) (he : paint e=some i) :
      K.Adj v w ∧ p.label v w=i := by
    obtain ⟨inK,same⟩ := filled he
    exact ⟨K.mem_edgeSet.mp (pair ▸ inK),by rw [pair] at same;exact same⟩
  have safe (e : G.edgeSet) (v : V) (i : C) (he : paint e=some i) (hv : v∈e.val) : i∈P v := by
    obtain ⟨w,eq⟩ := Sym2.mem_iff_exists.mp hv
    obtain ⟨adj,col⟩ := label eq he
    exact col ▸ p.permitted _ _ adj
  let Q : PartialTotalColoring G C := ⟨c,paint,fun e f v i ve vf he hf => by
    obtain ⟨w,ew⟩ := Sym2.mem_iff_exists.mp ve
    obtain ⟨u,fu⟩ := Sym2.mem_iff_exists.mp vf
    obtain ⟨adj,eq⟩ := label ew he
    obtain ⟨adj',eq'⟩ := label fu hf
    exact Subtype.ext (ew.trans ((p.proper _ _ _ adj adj' (eq.trans eq'.symm)) ▸ fu.symm)),
    fun e v i hv he => avoid v i (safe _ _ _ he hv)⟩
  have hit (x y : V) (h : K.Adj x y) : Q.edge ⟨s(x,y),le h⟩=some (p.label x y) := by
    change (if s(x,y)∈K.edgeSet then some (color s(x,y)) else none)=_
    exact ite_eq_left (K.mem_edgeSet.mpr h)
  refine ⟨Q,rfl,?_,hit,safe,?_⟩
  · intro e
    by_cases h : e.val∈K.edgeSet <;> simp [Q,paint,h]
  · intro v
    ext i
    simp only [afterBoundary,ListEdgeColoring.free,mem_filter,mem_sdiff]
    apply and_congr_right
    intro hi
    constructor
    · intro free seen
      obtain ⟨w,hw,eq⟩ := mem_image.mp seen
      have adj := (K.mem_neighborFinset _ _).mp hw
      exact free.2 ⟨s(v,w),le adj⟩ (Sym2.mem_mk_left _ _) ((hit _ _ adj).trans (congrArg some eq))
    · intro absent
      refine ⟨avoid _ _ hi,?_⟩
      intro e hv he
      obtain ⟨w,eq⟩ := Sym2.mem_iff_exists.mp hv
      obtain ⟨adj,col⟩ := label eq he
      exact absent (mem_image.mpr ⟨w,(K.mem_neighborFinset _ _).mpr adj,col⟩)
end Conformability.CrossingSelection
