import Conformability.TerminalThreeShore
import Conformability.SingleLargeObstruction

namespace Conformability
open SimpleGraph Finset
open scoped Classical
open private cls sz from Conformability.SeparatorSwap
open private component_closed from Conformability.SecondClassCells

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}

private theorem outside_pair_budget {Y : Finset V} (c : G.Coloring (Fin (D+1)))
    (hc : ExtremalSaturated Y c) (room : D+1+deficiency G D ≤ Fintype.card V)
    (i : Fin (D+1)) (odd : sz c i%2=1) :
    ∃ p : ℕ, Fintype.card V=sz c i+D+2*p+deficiency G D := by
  classical
  let L := (univ : Finset (Fin (D+1))).erase i
  have pos (l : Fin (D+1)) : 0 < sz c l := (extremal_class_sizes Y c hc room l).1
  have row (l : Fin (D+1)) : sz c l =
      1+evenClassIndicator (sz c l)+2*((sz c l-1)/2) := by
    have := pos l
    unfold evenClassIndicator
    omega
  have m := sum_erase_add univ (sz c) (mem_univ i)
  change (∑ l ∈ L, sz c l)+sz c i = ∑ l, sz c l at m
  have tot : (∑ l, sz c l) = Fintype.card V := sum_colorClassSize _
  have parity := sum_erase_add univ (fun l => evenClassIndicator (sz c l)) (mem_univ i)
  have no : evenClassIndicator (sz c i)=0 := by simp [evenClassIndicator,odd]
  change (∑ l ∈ L, evenClassIndicator (sz c l))+_ = _ at parity
  rw [no,add_zero] at parity
  have f : (∑ l ∈ L, evenClassIndicator (sz c l))=deficiency G D := parity.trans hc.1.1
  have eq := sum_congr (s₁ := L) rfl (fun l _ => row l)
  have lc : L.card=D := by simp [L]
  rw [sum_add_distrib,sum_add_distrib,sum_const,Nat.nsmul_eq_mul,mul_one,lc,f,←mul_sum] at eq
  refine ⟨∑ l ∈ L, (sz c l-1)/2,?_⟩
  rw [tot,eq] at m
  omega

/-- After deleting an odd large color and a small Tutte separator, every
residual component has the required supply for triples. Three distinct
components would give a better coloring. -/
theorem at_most_two_ample_components {Y : Finset V} (c : G.Coloring (Fin (D+1)))
    (hc : ExtremalSaturated Y c) (room : D+1+deficiency G D ≤ Fintype.card V)
    (order : Fintype.card V+1 ≤ 2*D) (i : Fin (D+1))
    (large : 5 ≤ sz c i) (odd : sz c i%2=1) (X : Finset V)
    (gap : deficiency G D+2*X.card+4 ≤ D-sz c i)
    (ample : ∀ C : (requestGraph G (cls c i ∪ X) ∅).ConnectedComponent,
      D-(cls c i ∪ X).card < (residualComponentVertices (cls c i ∪ X) ∅ C).card) :
    ∀ A B C : (requestGraph G (cls c i ∪ X) ∅).ConnectedComponent, A=B ∨ A=C ∨ B=C := by
  classical
  let I := cls c i
  let Z := I ∪ X
  let K := requestGraph G Z ∅
  let cell (C : K.ConnectedComponent) := residualComponentVertices Z ∅ C
  obtain ⟨p,hp⟩ := outside_pair_budget c hc room i odd
  let d := deficiency G D
  let q := p+1
  have zcard : Z.card ≤ I.card+X.card := card_union_le _ _
  have num : q+d+1 ≤ D-Z.card+1 := by
    change Fintype.card V=I.card+D+2*p+d at hp
    change d+2*X.card+4≤D-I.card at gap
    dsimp [q];omega
  have supply (C : K.ConnectedComponent) : q+d+1 ≤ (cell C).card :=
    num.trans (ample C)
  obtain ⟨part,dis,_⟩ := component_cells_partition (G := G) Z ∅
  have edge (C C' : K.ConnectedComponent) (ne : C≠C') (v : V) (vc : v∈cell C)
      (w : V) (wc : w∈cell C') : ¬G.Adj v w := by
    intro e
    have wz := mem_compl.mp ((part C').2 wc)
    exact Finset.disjoint_left.mp (dis C C' ne) (component_closed vc wz e (by simp)) wc
  have avoid (C : K.ConnectedComponent) : Disjoint I (cell C) :=
    Finset.disjoint_left.mpr fun w wi wc => (mem_compl.mp ((part C).2 wc)) (mem_union_left _ wi)
  intro A B C
  by_contra! diff
  obtain ⟨ab,ac,bc⟩ := diff
  exact no_three_ample_shores c hc i large odd (cell A) (cell B) (cell C) q d rfl
    (by dsimp [q,d];omega) (dis A B ab) (dis A C ac) (dis B C bc)
    (disjoint_union_right.mpr ⟨disjoint_union_right.mpr ⟨avoid A,avoid B⟩,avoid C⟩)
    (edge A B ab) (edge A C ac) (edge B C bc) (supply A) (supply B) (by have := supply C;omega)

end Conformability
