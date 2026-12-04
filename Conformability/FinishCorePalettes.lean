import Conformability.FinitePaletteCompletion
import Conformability.ColorBoundaryEdges
import Conformability.Walks

namespace Conformability.CrossingSelection
open SimpleGraph Finset
open scoped Classical

variable {V C : Type*} [Fintype V] {G : SimpleGraph V}

def internal (W : Finset V) (e : G.edgeSet) : Prop := ∀ v∈e.val, v∈W

omit [Fintype V] in
private theorem repr_pair (e : Sym2 V) : ∃ x y, e=s(x,y) := by
  induction e using Sym2.inductionOn with
  | _ x y => exact ⟨x,y,rfl⟩

private theorem insert_core (Q : PartialTotalColoring G C) (W : Finset V) (P : W → Finset C)
    (allowed : V → Finset C) (safe : ∀ e v i, Q.edge e=some i → v∈e.val → i∈allowed v)
    (sub : ∀ w, P w⊆allowed w.val) (available : ∀ w i, i∈P w → Q.Free w.val i)
    (unused : ∀ e, internal W e → Q.edge e=none)
    (f : (G.induce (W : Set V)).lineGraph.Coloring C)
    (real : Overfull.Realizes (G.induce (W : Set V)) (fun w => (P w : Set C)) f) :
    ∃ R : PartialTotalColoring G C, R.vertex=Q.vertex ∧ (∀ e i, Q.edge e=some i → R.edge e=some i) ∧
      (∀ e, internal W e → (R.edge e).isSome) ∧ (∀ e, ¬internal W e → R.edge e=Q.edge e) ∧
      (∀ v∉W, ∀ i, Q.Free v i → R.Free v i) ∧ ∀ e v i, R.edge e=some i → v∈e.val → i∈allowed v := by
  classical
  let S := univ.filter (internal W : G.edgeSet → Prop)
  let H := G.induce (W : Set V)
  have project (e : S) : ∃ g : H.edgeSet, Sym2.map (Subtype.val : W → V) g.val=e.val.val := by
    obtain ⟨x,y,eq⟩ := repr_pair e.val.val
    have inside := (mem_filter.mp e.property).2
    let a : W := ⟨x,inside _ (eq ▸ Sym2.mem_mk_left _ _)⟩
    let b : W := ⟨y,inside _ (eq ▸ Sym2.mem_mk_right _ _)⟩
    have xa : H.Adj a b := G.mem_edgeSet.mp (eq ▸ e.val.property)
    exact ⟨⟨s(a,b),xa⟩,eq.symm⟩
  choose edge eq using project
  have lift (e : S) (v : V) (hv : v∈e.val.val) : ∃ w : W, w∈(edge e).val ∧ w.val=v := by
    rw [←eq] at hv;exact Sym2.mem_map.mp hv
  obtain ⟨R,vert,paint,outside,prev,requests⟩ := Q.color_edges S (fun e => f (edge e))
    (fun e => unused _ (mem_filter.mp e.property).2) (fun e v hv => by
      obtain ⟨w,inc,rfl⟩ := lift _ _ hv
      exact available w _ ((real w _).mpr ⟨edge e,inc,rfl⟩)) (fun e e' v hv hv' same => by
      obtain ⟨w,inc,rfl⟩ := lift _ _ hv
      obtain ⟨z,inc',hz⟩ := lift _ _ hv'
      have wz : z=w := Subtype.ext hz
      have sameEdge : edge e=edge e' := by
        by_contra diff
        exact f.valid (lineGraph_adj_iff_exists.mpr ⟨diff,w,inc,wz ▸ inc'⟩) same
      exact Subtype.ext (Subtype.ext ((eq _).symm.trans ((congrArg (fun t : H.edgeSet =>
        Sym2.map (Subtype.val : W → V) t.val) sameEdge).trans (eq _)))))
  refine ⟨R,vert,prev,fun e h => ?_,fun e h => outside _ (by simpa [S] using h),?_,?_⟩
  · have u := paint ⟨e,mem_filter.mpr ⟨mem_univ _,h⟩⟩
    rw [show R.edge e=some _ from u];rfl
  · intro v hv i free
    exact (requests _ _).mpr ⟨free,fun e h => (hv ((mem_filter.mp e.property).2 _ h)).elim⟩

  · intro e v i hi hv
    by_cases inS : e∈S
    · let j : S := ⟨e,inS⟩
      obtain ⟨w,inc,rfl⟩ := lift j v hv
      have eqi := Option.some.inj ((paint j).symm.trans hi)
      exact eqi ▸ sub w ((real w _).mpr ⟨edge j,inc,rfl⟩)
    · exact safe e v i ((outside _ inS).symm.trans hi) hv

/-- After parity correction on both shores the two ordinary prescribed-
palette applications complete the same partial coloring of the whole graph. -/
theorem finish_two_core_palettes :
    ∃ ε : ℝ, 0<ε ∧ ∃ N : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] {q : ℕ}, 0<q → ∀ (Q : PartialTotalColoring G (Fin q)) (A B : Finset V),
      Disjoint A B → (∀ e, internal A e ∨ internal B e → Q.edge e=none) →
      (∀ e, ¬internal A e → ¬internal B e → (Q.edge e).isSome) →
      ∀ allowed : V → Finset (Fin q), (∀ e v i, Q.edge e=some i → v∈e.val → i∈allowed v) →
      ∀ (P : A → Finset (Fin q)) (R : B → Finset (Fin q)),
      (∀ w, P w⊆allowed w.val) → (∀ w, R w⊆allowed w.val) →
      (∀ w i, i∈P w → Q.Free w.val i) → (∀ w i, i∈R w → Q.Free w.val i) →
      (∀ w, (P w).card=(G.induce (A : Set V)).degree w) →
      (∀ w, (R w).card=(G.induce (B : Set V)).degree w) →
      (∀ w, ((q-(P w).card:ℕ):ℝ)≤ε*A.card) → (∀ w, ((q-(R w).card:ℕ):ℝ)≤ε*B.card) →
      (∀ i, Even ((univ.filter (fun w => i∈P w)).card) ∧ ((univ.filter (fun w => i∉P w)).card:ℝ)≤ε*A.card) →
      (∀ i, Even ((univ.filter (fun w => i∈R w)).card) ∧ ((univ.filter (fun w => i∉R w)).card:ℝ)≤ε*B.card) →
      N≤A.card → N≤B.card → 3*A.card≤4*(G.induce (A : Set V)).minDegree →
      3*B.card≤4*(G.induce (B : Set V)).minDegree →
      ∃ col : TotalColoring G q, col.vertex=Q.vertex ∧ (∀ e i, Q.edge e=some i → col.edge e=i) ∧
        ∀ e v, v∈e.val → col.edge e∈allowed v := by
  obtain ⟨ε,pos,N,complete⟩ := ordinary_palette_on_fintypes (1/4) (by norm_num) 3 (by decide) (by omega)
  refine ⟨ε,pos,N,?_⟩
  intro V _ _ G _ q qp Q A B ab unused colored allowed safe P R subA subB freeA freeB sizeA sizeB rowA rowB colA colB bigA bigB degA degB
  have cardCore (W : Finset V) : Fintype.card (W : Set V)=W.card := Fintype.card_coe W
  have walks (W : Finset V) (deg : 3*W.card≤4*(G.induce (W : Set V)).minDegree) (x y : W) :
      (1/4:ℝ)*(Fintype.card ↥W:ℝ)^(3-1)≤(((G.induce (W : Set V)).finsetWalkLength 3 x y).card:ℝ) := by
    let H := G.induce (W : Set V)
    let m := W.card
    let d := H.minDegree
    have count := three_walks_lower_bound H x y
    rw [cardCore] at count
    rw [Fintype.card_coe]
    change d*(2*d-m)≤_ at count
    change 3*m≤4*d at deg
    have sub : m≤2*(2*d-m) := by omega
    have mul := Nat.mul_le_mul (show m≤2*d by omega) sub
    have qbd : W.card^2≤4*(H.finsetWalkLength 3 x y).card := by change m^2≤_;nlinarith
    have rr : (W.card:ℝ)^2≤4*(((H.finsetWalkLength 3 x y).card):ℝ) := by exact_mod_cast qbd
    norm_num;linarith
  obtain ⟨f,hf⟩ := complete (G.induce (A : Set V)) P (by simpa using qp) (by simpa using bigA) sizeA
    (by intro w;rw [Fintype.card_fin,cardCore];exact rowA w) (by intro i;rw [cardCore];convert colA i using 1) (walks A degA)
  obtain ⟨g,hg⟩ := complete (G.induce (B : Set V)) R (by simpa using qp) (by simpa using bigB) sizeB
    (by intro w;rw [Fintype.card_fin,cardCore];exact rowB w) (by intro i;rw [cardCore];convert colB i using 1) (walks B degB)
  obtain ⟨Q₁,v1,oldA,insideA,outA,other,safe1⟩ := insert_core Q A P allowed safe subA freeA (fun e h => unused _ (.inl h)) f hf
  have apart (e : G.edgeSet) (hb : internal B e) : ¬internal A e := by
    obtain ⟨x,y,eq⟩ := repr_pair e.val
    have mem : x∈e.val := eq ▸ Sym2.mem_mk_left _ _
    exact fun ha => Finset.disjoint_left.mp ab (ha _ mem) (hb _ mem)
  obtain ⟨Q₂,v2,oldB,insideB,_,_,safe2⟩ := insert_core Q₁ B R allowed safe1 subB (fun w i hr =>
    other _ (fun h => Finset.disjoint_left.mp ab h w.property) i (freeB _ _ hr))
    (fun e h => (outA _ (apart e h)).trans (unused _ (.inr h))) g hg
  have all' (e : G.edgeSet) : (Q₂.edge e).isSome := by
    by_cases b : internal B e
    · exact insideB e b
    have ha : (Q₁.edge e).isSome := by
      by_cases a : internal A e
      · exact insideA e a
      · rw [outA _ a];exact colored _ a b
    obtain ⟨i,hi⟩ := Option.isSome_iff_exists.mp ha
    rw [oldB _ _ hi];rfl
  let f₂ (e : G.edgeSet) := (Q₂.edge e).get (all' e)
  have eq₂ (e : G.edgeSet) : Q₂.edge e=some (f₂ e) := (Option.some_get _).symm
  refine ⟨⟨Q₂.vertex,Coloring.mk f₂ (fun {e g} h same => ?_),fun e v hv => Q₂.compatible e v _ hv (eq₂ e)⟩,v2.trans v1,
    fun e i hi => Option.some.inj ((eq₂ e).symm.trans (oldB _ _ (oldA _ _ hi))),
    fun e v hv => safe2 e v _ (eq₂ e) hv⟩
  obtain ⟨ne,v,he,hg⟩ := lineGraph_adj_iff_exists.mp h
  exact ne (Q₂.proper e g v _ he hg (eq₂ e) ((eq₂ g).trans (congrArg some same.symm)))
end Conformability.CrossingSelection
