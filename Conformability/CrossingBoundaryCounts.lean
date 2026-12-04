import Conformability.ColorCrossingBoundary

namespace Conformability.CrossingSelection
open SimpleGraph Finset
open scoped Classical
open private pair_exists from Conformability.ColorCrossingBoundary

variable {V C : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Every distinct edge at a vertex yields a distinct neighbor. -/
theorem edge_load_neighbor_bound (S : Finset G.edgeSet) (v : V) (W : Finset V)
    (other : ∀ (e : S) w, e.val.val=s(v,w) → w∈W) :
    edgeLoad S v≤(G.neighborFinset v∩W).card := by
  classical
  let I := univ.filter (fun e : S => v∈e.val.val)
  have pick (i : I) := Sym2.mem_iff_exists.mp (mem_filter.mp i.property).2
  choose f eq using pick
  let g (i : I) : ↥(G.neighborFinset v∩W) := ⟨f i,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr
    (G.mem_edgeSet.mp ((eq i) ▸ i.val.val.property)),other i.val _ (eq i)⟩⟩
  have inj : Function.Injective g := by
    intro i j h
    have same : f i=f j := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext (Subtype.ext ((eq i).trans ((congrArg (fun w => s(v,w)) same).trans (eq j).symm))))
  have co : I.card=edgeLoad S v := by
    unfold edgeLoad;congr 1
  rw [←co]
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective g inj

omit [Fintype V] [DecidableRel G.Adj] in
/-- Twice the number of direct edges is their incidence count on the two
cores. This proves the total budget needed for the least-used color rule. -/
theorem direct_edge_budget (S : Finset G.edgeSet) (A B : Finset V)
    (direct : ∀ e : S, ∃ a∈A, ∃ b∈B, e.val.val=s(a,b))
    (b : ℕ) (cap : ∀ v∈A∪B, edgeLoad S v≤b) : 2*S.card≤(A∪B).card*b := by
  classical
  let W := A∪B
  have count (e : S) : (W.filter (fun v => v∈e.val.val)).card=2 := by
    obtain ⟨x,hx,y,hy,eq⟩ := direct e
    have diff : x≠y := (G.mem_edgeSet.mp (eq ▸ e.val.property)).ne
    have h : W.filter (fun v => v∈e.val.val)={x,y} := by
      ext v
      rw [mem_filter,eq,Sym2.mem_iff,mem_insert,mem_singleton]
      exact ⟨And.right,fun p => ⟨p.elim (fun h => h ▸ mem_union_left _ hx) (fun h => h ▸ mem_union_right _ hy),p⟩⟩
    rw [h,card_pair diff]
  have side (v : V) : edgeLoad S v=∑ e : S, if v∈e.val.val then 1 else 0 := by
    rw [←card_filter];rfl
  have mass : (∑ v∈W, edgeLoad S v)=2*S.card := by
    simp_rw [side]
    rw [sum_comm]
    have s (e : S) : (∑ v∈W, if v∈e.val.val then 1 else 0)=2 := by rw [←card_filter];exact count e
    simp [s,Nat.mul_comm]
  rw [←mass]
  simpa only [sum_const,Nat.nsmul_eq_mul] using sum_le_sum (s:=W) cap

omit [DecidableRel G.Adj] in
/-- At most two vertices lose a color on each edge assigned that color. -/
theorem vertices_using_color (S : Finset G.edgeSet) (f : S → C) (l : C) (b : ℕ)
    (load : (univ.filter (fun i => f i=l)).card≤b) :
    (univ.filter (fun v => ∃ e : S, v∈e.val.val ∧ f e=l)).card≤2*b := by
  classical
  let F := univ.filter (fun i => f i=l)
  let ends (e : S) := univ.filter (fun v => v∈e.val.val)
  have each (e : S) : (ends e).card≤2 := by
    obtain ⟨x,y,h⟩ := pair_exists e.val.val
    have sub : ends e⊆{x,y} := fun v hv => by simpa [ends,h,Sym2.mem_iff] using hv
    exact (card_le_card sub).trans card_le_two
  have sub : univ.filter (fun v => ∃ e : S, v∈e.val.val ∧ f e=l) ⊆ F.biUnion ends := by
    intro v hv;obtain ⟨e,he,eq⟩ := (mem_filter.mp hv).2
    exact mem_biUnion.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,eq⟩,mem_filter.mpr ⟨mem_univ _,he⟩⟩
  have d := (card_biUnion_le (s:=F) (t:=ends)).trans (sum_le_sum (fun e _ => each e))
  simp only [sum_const,Nat.nsmul_eq_mul] at d
  change F.card≤b at load
  exact (card_le_card sub).trans (d.trans (by omega))
end Conformability.CrossingSelection
