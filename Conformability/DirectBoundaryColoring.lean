import Conformability.CrossingBoundaryCounts

set_option maxHeartbeats 1400000

namespace Conformability.CrossingSelection
open SimpleGraph Finset
open scoped Classical

variable {V C : Type*} [Fintype V] [Fintype C] [dc : DecidableEq C] [Nonempty C] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [DecidableRel G.Adj] in
/-- Color the remaining direct edges between the two cores without using
any reserved label. Every label is used on at most 4b such edges and its
newly excluded vertices form a set of size at most 8b. -/
theorem color_direct_boundary (Q : PartialTotalColoring G C) (S : Finset G.edgeSet) (A B : Finset V)
    (F : V → Finset C) (b : ℕ) (large : 100*b≤Fintype.card C) (pos : 0<b)
    (order : A.card+B.card≤3*Fintype.card C)
    (direct : ∀ e : S, ∃ a∈A, ∃ v∈B, e.val.val=s(a,v))
    (cap : ∀ v∈A∪B, edgeLoad S v≤b) (blocked : ∀ v∈A∪B, (F v).card≤3*b)
    (unused : ∀ e : S, Q.edge e.val=none)
    (free : ∀ v∈A∪B, ∀ i∉F v, Q.Free v i) :
    ∃ (R : PartialTotalColoring G C) (f : S → C), R.vertex=Q.vertex ∧
      (∀ e : S, R.edge e.val=some (f e) ∧ ∀ v∈e.val.val, f e∉F v) ∧
      (∀ e∉S, R.edge e=Q.edge e) ∧ (∀ i, (univ.filter (fun e => f e=i)).card≤4*b) ∧
      (∀ i, (univ.filter (fun v => ∃ e : S, v∈e.val.val ∧ f e=i)).card≤8*b) ∧
      ∀ v i, R.Free v i ↔ Q.Free v i ∧ ∀ e : S, v∈e.val.val → f e≠i := by
  classical
  have standard : dc=Classical.decEq C := Subsingleton.elim _ _
  subst dc
  let q := Fintype.card C
  have shore (e : S) (v) (hv : v∈e.val.val) : v∈A∪B := by
    obtain ⟨x,hx,y,hy,eq⟩ := direct e
    rw [eq,Sym2.mem_iff] at hv
    exact hv.elim (fun h => h ▸ mem_union_left _ hx) (fun h => h ▸ mem_union_right _ hy)
  have size := direct_edge_budget S A B direct b cap
  have total := Nat.mul_le_mul_right b ((card_union_le A B).trans order)
  have scale : 3*q ≤ 8*(q/2) := by change 100*b≤q at large;omega
  have suff := Nat.mul_le_mul_right b scale
  have twice : 2*S.card≤2*((q/2)*(4*b)) := size.trans (total.trans (suff.trans_eq (by ring)))
  have budget : S.card ≤ (q/2)*(4*b) := by omega
  obtain ⟨R,f,vert,inside,outside,counts,requests⟩ := color_with_vertex_exclusions Q S F (q/2) (4*b) unused
    (fun e v hv => free v (shore e v hv)) (fun e x y pair => by
      have xv := shore e x (pair ▸ Sym2.mem_mk_left _ _)
      have yv := shore e y (pair ▸ Sym2.mem_mk_right _ _)
      have xload := cap x xv;have yload := cap y yv
      have xban := blocked x xv;have yban := blocked y yv
      change 100*b≤q at large
      change _≤q;omega) budget
  exact ⟨R,f,vert,inside,outside,counts,fun i => (vertices_using_color S f i _ (counts i)).trans (by omega),requests⟩

/-- The non-path edges inside the exceptional set avoid its reserved labels.
An independent subset may initially lose half the palette. -/
theorem color_internal_boundary (Q : PartialTotalColoring G C) (S : Finset G.edgeSet) (U Z : Finset V)
    (F : V → Finset C) (b : ℕ) (large : 100*b≤Fintype.card C) (pos : 0<b)
    (usize : U.card≤b) (inside : ∀ (e : S) v, v∈e.val.val → v∈U)
    (indep : ∀ x∈Z, ∀ y∈Z, ¬G.Adj x y)
    (mild : ∀ v∈U, v∉Z → (F v).card≤3*b) (heavy : ∀ v∈U, (F v).card≤Fintype.card C/2+3*b)
    (unused : ∀ e : S, Q.edge e.val=none) (free : ∀ v∈U, ∀ i∉F v, Q.Free v i) :
    ∃ (R : PartialTotalColoring G C) (f : S → C), R.vertex=Q.vertex ∧
      (∀ e : S, R.edge e.val=some (f e) ∧ ∀ v∈e.val.val, f e∉F v) ∧
      (∀ e∉S, R.edge e=Q.edge e) ∧
      ∀ v i, R.Free v i ↔ Q.Free v i ∧ ∀ e : S, v∈e.val.val → f e≠i := by
  classical
  have load (v : V) : edgeLoad S v≤b := (edge_load_neighbor_bound S v U (fun e w h => inside e w (h ▸ Sym2.mem_mk_right _ _))).trans
    ((card_le_card inter_subset_right).trans usize)
  obtain ⟨R,f,vert,part,outside,_,requests⟩ := color_with_vertex_exclusions Q S F 1 S.card unused
    (fun e v hv => free v (inside e v hv)) (fun e x y h => by
      have xu := inside e x (h ▸ Sym2.mem_mk_left _ _)
      have yu := inside e y (h ▸ Sym2.mem_mk_right _ _)
      have lx := load x;have ly := load y
      by_cases xz : x∈Z
      · have yz : y∉Z := fun hy => indep x xz y hy (G.mem_edgeSet.mp (h ▸ e.val.property))
        have := heavy x xu;have := mild y yu yz;omega
      · have := mild x xu xz;have := heavy y yu;omega) (by simp)
  exact ⟨R,f,vert,part,outside,requests⟩
end Conformability.CrossingSelection
