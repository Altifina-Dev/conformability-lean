import Conformability.SplitRemainingCores
import Conformability.FixedPaletteCrossings

namespace Conformability.CrossingSelection
open SimpleGraph Finset
open scoped Classical
open private repr_pair from Conformability.FinishCorePalettes
open private surviving_eq_afterPaths from Conformability.TwoCoreSwitching

variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C] [Nonempty C]
  {G : SimpleGraph V} [DecidableRel G.Adj] {T : SimpleGraph C} [DecidableRel T.Adj] {A B : Finset V}

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem first_touch (p : MarkedCrossing G A B) : p.path.Touches p.start.val :=
  Or.inl ((p.left _ p.start (Or.inl rfl)).mpr ⟨rfl,rfl⟩)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem last_touch (p : MarkedCrossing G A B) : p.path.Touches p.finish.val :=
  Or.inr ((p.right _ p.finish (Or.inr rfl)).mpr ⟨rfl,rfl⟩)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem path_leaves_shores (p : MarkedCrossing G A B) (e : G.edgeSet) (used : p.path.Uses e) :
    ¬internal A e ∧ ¬internal B e := by
  obtain ⟨x,y,eq⟩ := repr_pair e.val
  have xh : x∈e.val := eq ▸ Sym2.mem_mk_left _ _
  have yh : y∈e.val := eq ▸ Sym2.mem_mk_right _ _
  have ne := (G.mem_edgeSet.mp (eq ▸ e.property)).ne
  constructor
  · intro inside
    let a : A := ⟨x,inside x xh⟩
    let b : A := ⟨y,inside y yh⟩
    exact ne (congrArg Subtype.val (((p.left e a used).mp xh).1.symm.trans ((p.left e b used).mp yh).1))
  · intro inside
    let a : B := ⟨x,inside x xh⟩
    let b : B := ⟨y,inside y yh⟩
    exact ne (congrArg Subtype.val (((p.right e a used).mp xh).1.symm.trans ((p.right e b used).mp yh).1))

omit [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C] [Nonempty C] [DecidableRel G.Adj] in
private theorem lists_after {Q R : PartialTotalColoring G C} (P : V → Finset C)
    (vert : R.vertex=Q.vertex) (keep : ∀ e i, Q.edge e=some i → R.edge e=some i) (v : V) :
    ((afterBoundary P Q v).filter (R.Free v))=afterBoundary P R v := by
  ext i
  simp only [afterBoundary,mem_filter]
  constructor
  · intro h;exact ⟨h.1.1,h.2⟩
  · rintro ⟨mem,free⟩
    refine ⟨⟨mem,?_,fun e hv hi => free.2 e hv (keep _ _ hi)⟩,free⟩
    simpa only [←vert] using free.1

/-- Make both core palette columns even from the exact initial lists and
the partial coloring of the non-path boundary. The final coloring keeps
the assigned edges, gives a permitted tree label to every path edge and
retains every original vertex and palette constraint. -/
theorem switch_prepared_paths (Q : PartialTotalColoring G C) (P : V → Finset C) (ab : Disjoint A B)
    (L : PathLabels T) (conn : T.Connected) (cross : T.edgeSet → MarkedCrossing G A B)
    (dis : ∀ e i j, (cross i).path.Uses e → (cross j).path.Uses e → i=j)
    (separate : ∀ i j v c, (cross i).path.Touches v → (cross j).path.Touches v → c∈i.val → c∈j.val → i=j)
    (allowed : ∀ i v c, (cross i).path.Touches v → c∈i.val → c∈P v ∧ Q.Free v c)
    (rows : ∀ v, (P v).card=G.degree v) (even : ∀ i, Even ((univ.filter (fun v => i∈P v)).card))
    (avoid : ∀ v i, i∈P v → Q.vertex v≠i) (safe : ∀ e v i, Q.edge e=some i → v∈e.val → i∈P v)
    (missing : ∀ e, Q.edge e=none ↔ (internal A e ∨ internal B e) ∨ ∃ i, (cross i).path.Uses e) :
    ∃ R : PartialTotalColoring G C, R.vertex=Q.vertex ∧ (∀ e i, Q.edge e=some i → R.edge e=some i) ∧
      (∀ e, R.edge e=none ↔ internal A e ∨ internal B e) ∧
      (∀ e v i, R.edge e=some i → v∈e.val → i∈P v) ∧
      (∀ e i, R.edge e=some i → Q.edge e=some i ∨ ∃ j, (cross j).path.Uses e ∧ i∈j.val) ∧
      (∀ a : A, (afterBoundary P R a.val).card=(G.induce (A : Set V)).degree a) ∧
      (∀ b : B, (afterBoundary P R b.val).card=(G.induce (B : Set V)).degree b) ∧
      ∀ i, Even ((univ.filter (fun a : A => i∈afterBoundary P R a.val)).card) ∧
        Even ((univ.filter (fun b : B => i∈afterBoundary P R b.val)).card) := by
  classical
  let path (i : T.edgeSet) := (cross i).path
  let a (i : T.edgeSet) := (cross i).start
  let b (i : T.edgeSet) := (cross i).finish
  let SA : ReservedShore T A := ⟨fun v => afterBoundary P Q v.val,a,
    fun i l h => mem_filter.mpr (allowed i _ l (first_touch _) h),fun i j eq c h k =>
      separate _ _ _ _ (first_touch _) (congrArg Subtype.val eq ▸ first_touch _) h k⟩
  let SB : ReservedShore T B := ⟨fun v => afterBoundary P Q v.val,b,
    fun i l h => mem_filter.mpr (allowed i _ l (last_touch _) h),fun i j eq c h k =>
      separate _ _ _ _ (last_touch _) (congrArg Subtype.val eq ▸ last_touch _) h k⟩
  let left : PathEndsOn path (fun i => (path i).first) a := ⟨Function.Embedding.subtype _,fun _ => Or.inl rfl,
    fun i e w => (cross i).left e w⟩
  let right : PathEndsOn path (fun i => (path i).last) b := ⟨Function.Embedding.subtype _,fun _ => Or.inr rfl,
    fun i e w => (cross i).right e w⟩
  have run (r : T.edgeSet → Bool) : ∃ R : PartialTotalColoring G C, R.vertex=Q.vertex ∧
      (∀ e i, Q.edge e=some i → R.edge e=some i) ∧ (∀ e, R.edge e=none ↔ internal A e ∨ internal B e) ∧
      (∀ e v i, R.edge e=some i → v∈e.val → i∈P v) ∧
      (∀ e i, R.edge e=some i → Q.edge e=some i ∨ ∃ j, (path j).Uses e ∧ i∈j.val) ∧
      (∀ v : A, SA.remaining L r v=afterBoundary P R v.val) ∧
      ∀ v : B, SB.remaining L (fun i => xor (r i) (PathLabels.detour path i)) v=afterBoundary P R v.val := by
    obtain ⟨R,vert,out,keep,first,last⟩ := L.color_crossing_paths path Q dis separate
      (fun i v l hv hl => (allowed _ _ _ hv hl).2) (fun i e h => (missing e).mpr (.inr ⟨i,h⟩)) r
    have paint (i e) (h : (path i).Uses e) : ∃ c∈i.val, R.edge e=some c := by
      rcases h with rfl|rfl
      · exact ⟨_,L.supplied_mem _ i,first i⟩
      · exact ⟨_,L.supplied_mem _ i,last i⟩
    have source (e : G.edgeSet) (c : C) (he : R.edge e=some c) :
        Q.edge e=some c ∨ ∃ j, (path j).Uses e ∧ c∈j.val := by
      by_cases cover : ∃ j, (path j).Uses e
      · obtain ⟨j,hj⟩ := cover
        obtain ⟨k,hk,eq⟩ := paint j e hj
        exact .inr ⟨j,hj,Option.some.inj (eq.symm.trans he) ▸ hk⟩
      · exact .inl ((out _ (not_exists.mp cover)).symm.trans he)
    have m (e : G.edgeSet) : R.edge e=none ↔ internal A e ∨ internal B e := by
      by_cases cover : ∃ j, (path j).Uses e
      · obtain ⟨j,hj⟩ := cover
        obtain ⟨k,_,eq⟩ := paint j e hj
        obtain ⟨ha,hb⟩ := path_leaves_shores (cross j) e hj
        simp [eq,ha,hb]
      · rw [out _ (not_exists.mp cover),missing]
        exact or_iff_left cover
    refine ⟨R,vert,keep,m,fun e v i he hv => (source e i he).elim (fun old => safe e v i old hv)
      (fun h => h.elim (fun j u => (allowed j v i ((path j).touches_of_use u.1 hv) u.2).1)),source,?_,?_⟩
    · have eq := surviving_eq_afterPaths SA path _ left Q R (L.supplied r)
        (fun _ _ h => (mem_filter.mp h).2) vert out first
      intro v
      exact (congrFun eq v).symm.trans (lists_after P vert keep v.val)
    · have eq := surviving_eq_afterPaths SB path _ right Q R _ (fun _ _ h => (mem_filter.mp h).2) vert out last
      intro v
      exact (congrFun eq v).symm.trans (lists_after P vert keep v.val)
  obtain ⟨Q₀,v₀,_,m₀,s₀,_,l₀,r₀⟩ := run (fun _ => false)
  obtain ⟨ca,cb,_,global⟩ := split_remaining_cores Q₀ P A B ab rows even (by simpa only [v₀] using avoid) s₀ m₀
  simp only [Bool.false_xor] at r₀
  obtain ⟨flip,exA,exB,ec⟩ := ReservedShore.make_both_shores_even L conn SA SB
    (G.induce (A : Set V)) (G.induce (B : Set V)) (fun _ => false) (PathLabels.detour path)
    (fun v => (congrArg Finset.card (l₀ v)).trans (ca v)) (fun v => (congrArg Finset.card (r₀ v)).trans (cb v))
    (fun i => by simpa only [ReservedShore.demand,l₀,r₀] using global i)
  obtain ⟨R,vert,keep,missing',safe',source,left',right'⟩ := run flip
  refine ⟨R,vert,keep,missing',safe',source,?_,?_,?_⟩
  · simpa only [Bool.false_xor,left'] using exA
  · simpa only [Bool.xor_comm (x:=PathLabels.detour path _),right'] using exB
  · simpa only [Bool.false_xor,Bool.xor_comm (x:=PathLabels.detour path _),ReservedShore.demand,left',right'] using ec
end Conformability.CrossingSelection
