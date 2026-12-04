import Conformability.EvenCorePairs
import Conformability.DeficientDeletion

/-! Ensuring every singleton color can be used on a boundary edge in Lemma 5.3. -/

namespace Conformability

open Finset SimpleGraph
open scoped Classical
open private tally from Conformability.Pairs

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {D : ℕ}

private abbrev cls (c : V → Fin (D+1)) (l : Fin (D+1)) := univ.filter (fun v => c v = l)
private abbrev sz (c : V → Fin (D+1)) (l : Fin (D+1)) := (cls c l).card

/-- Convert the prescribed class count into the finite set of actual labels. -/
theorem classesOfSize_eq_card (c : G.Coloring (Fin (D+1))) (k : ℕ) :
    classesOfSize c k = (univ.filter (fun i => colorClassSize (fun v => c v) i = k)).card := by
  have align (i : Fin (D+1)) : tally (fun v => c v = i) = colorClassSize (fun v => c v) i := by
    unfold tally colorClassSize
    exact congrArg Finset.card (filter_congr_decidable _ _ _)
  unfold classesOfSize tally
  apply congrArg Finset.card
  ext i
  simp only [mem_filter,mem_univ,true_and]
  exact (congrArg (· = k) (align i)).to_iff

private theorem swap_into_pair (c : G.Coloring (Fin (D+1))) {x z : V}
    (only : ∀ w, c w = c x → w = x) (distinct : c x ≠ c z)
    (one : ∀ w, G.Adj x w → c w = c z → w = z) :
    ∃ c' : G.Coloring (Fin (D+1)), c' x = c z ∧ ∀ i, sz c' i = sz c i := by
  classical
  let e := Equiv.swap x z
  let val (w : V) := c (e w)
  have vx : val x = c z := by simp [val,e]
  have vz : val z = c x := by simp [val,e]
  have other (w : V) (wx : w ≠ x) (wz : w ≠ z) : val w = c w := by
    simp [val,e,Equiv.swap_apply_of_ne_of_ne wx wz]
  have first (w : V) (xw : G.Adj x w) : val x ≠ val w := by
    by_cases wz : w = z
    · rw [wz,vx,vz]; exact distinct.symm
    rw [vx,other w xw.ne.symm wz]
    exact fun eq => wz (one w xw eq.symm)
  have second (w : V) (zw : G.Adj z w) : val z ≠ val w := by
    intro eq
    have a : e w = x := only _ (eq.symm.trans vz)
    exact zw.ne (e.injective ((Equiv.swap_apply_right x z).trans a.symm))
  let c' : G.Coloring (Fin (D+1)) := Coloring.mk val (by
    intro u v uv
    by_cases ux : u = x
    · subst u; exact first v uv
    by_cases uz : u = z
    · subst u; exact second v uv
    by_cases vx' : v = x
    · subst v; exact (first u uv.symm).symm
    by_cases vz' : v = z
    · subst v; exact (second u uv.symm).symm
    simpa only [other u ux uz,other v vx' vz'] using c.valid uv)
  refine ⟨c',vx,fun i => ?_⟩
  simp only [sz,cls,card_filter]
  exact Equiv.sum_comp e (fun v => if c v = i then 1 else 0)

/-- When a singleton color is forbidden on every deficiency incidence, its vertex is the
only deficient one. There are more paired vertices than its neighbors, so it can exchange
with the partner of a paired nonneighbor. The class sizes are preserved. -/
theorem even_core_supported_pairs (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : ℕ) (c : G.Coloring (Fin (D+1))) (cap : ∀ v, G.degree v ≤ D)
    (order : D < Fintype.card V) (small : ∀ i, sz c i ≤ 2)
    (ones : classesOfSize c 1 = deficiency G D) :
    ∃ c' : G.Coloring (Fin (D+1)), (∀ i, sz c' i = sz c i) ∧
      ∀ i, sz c' i = 1 → ∃ v, G.degree v < D ∧ c' v ≠ i := by
  classical
  by_cases ok : ∀ i, sz c i = 1 → ∃ v, G.degree v < D ∧ c v ≠ i
  · exact ⟨c,fun _ => rfl,ok⟩
  push Not at ok
  obtain ⟨i,hi,locked⟩ := ok
  obtain ⟨x,hx⟩ := card_eq_one.mp hi
  have atI (v : V) : c v = i ↔ v = x := by
    have h : v ∈ cls c i ↔ c v = i := by simp [cls]
    rw [← h,hx,mem_singleton]
  have cx := (atI x).mpr rfl
  have full (v : V) (vx : v ≠ x) : G.degree v = D :=
    Nat.le_antisymm (cap v) (Nat.le_of_not_gt (fun h => vx ((atI v).mp (locked v h))))
  have mass := deficiency_of_sole G x full
  let L := univ.filter (fun j => sz c j = 1)
  let T := univ.filter (fun v => sz c (c v) = 1)
  have labels : L.card = deficiency G D := (classesOfSize_eq_card c 1).symm.trans ones
  have singletonVertices : T.card = L.card := by
    apply card_bij (fun v _ => c v)
    · intro v hv; exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2⟩
    · intro u hu v _ eq
      obtain ⟨z,hz⟩ := card_eq_one.mp ((mem_filter.mp hu).2 : sz c (c u) = 1)
      have a : u ∈ cls c (c u) := by simp [cls]
      have b : v ∈ cls c (c u) := by simp [cls,eq]
      rw [hz,mem_singleton] at a b
      exact a.trans b.symm
    · intro j hj
      have one : (cls c j).card = 1 := (mem_filter.mp hj).2
      obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (cls c j).card by omega)
      have zj := (mem_filter.mp hz).2
      exact ⟨z,mem_filter.mpr ⟨mem_univ _,zj.symm ▸ (mem_filter.mp hj).2⟩,zj⟩
  have positive : 0 < L.card := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have dx : G.degree x < D := by omega
  have many : (G.neighborFinset x).card < Tᶜ.card := by
    rw [card_neighborFinset_eq_degree,card_compl,singletonVertices,labels,mass]
    omega
  obtain ⟨y,hy,nonadj⟩ := exists_mem_notMem_of_card_lt_card many
  have two : sz c (c y) = 2 := by
    have pos := card_pos.mpr (show (cls c (c y)).Nonempty from ⟨y,by simp [cls]⟩)
    change 0 < sz c (c y) at pos
    have neq : sz c (c y) ≠ 1 := fun h => mem_compl.mp hy (mem_filter.mpr ⟨mem_univ _,h⟩)
    have upper := small (c y)
    omega
  have notxy : ¬ G.Adj x y := fun h => nonadj ((G.mem_neighborFinset x y).mpr h)
  have ymem : y ∈ cls c (c y) := by simp [cls]
  have one : ((cls c (c y)).erase y).card = 1 := by
    rw [card_erase_of_mem ymem]
    change sz c (c y)-1 = 1
    omega
  obtain ⟨z,hz⟩ := card_eq_one.mp one
  have zmem : z ∈ (cls c (c y)).erase y := hz ▸ mem_singleton_self z
  have cz : c z = c y := (mem_filter.mp (mem_of_mem_erase zmem)).2
  have distinct : c x ≠ c z := by
    intro eq
    have iy : i = c y := cx.symm.trans (eq.trans cz)
    rw [← iy] at two
    omega
  obtain ⟨out,atX,sizes⟩ := swap_into_pair c (fun v eq => (atI v).mp (eq.trans cx)) distinct
    (fun w adj eq => by
      have wy : w ≠ y := fun h => notxy (h ▸ adj)
      have mem : w ∈ (cls c (c y)).erase y :=
        mem_erase.mpr ⟨wy,mem_filter.mpr ⟨mem_univ _,eq.trans cz⟩⟩
      exact mem_singleton.mp (hz ▸ mem))
  refine ⟨out,sizes,fun j single => ⟨x,dx,?_⟩⟩
  intro eq
  have jy : j = c y := eq.symm.trans (atX.trans cz)
  rw [sizes,jy,two] at single
  omega

end Conformability
