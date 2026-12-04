import Conformability.MultiStarColoring
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! Residual request counts after coloring stars, for Lemmas 5.3 and 5.4. -/

namespace Conformability

open Finset SimpleGraph ListEdgeColoring
open scoped Classical
open private previous_color_at_leaves omitted_at_leaves from Conformability.MultiStarColoring

variable {V C : Type*} [Fintype V]

/-- Every color in a partial edge coloring serves an even number of vertices. -/
theorem ListEdgeColoring.even_used {K : SimpleGraph V} {P : V → Finset C}
    (p : ListEdgeColoring K P) (c : C) : Even ((univ.filter (fun v => c ∈ p.used v)).card) := by
  classical
  let M : SimpleGraph V := {
    Adj x y := K.Adj x y ∧ p.label x y = c
    symm := ⟨fun x y h => ⟨h.1.symm,(p.symm y x).trans h.2⟩⟩
    loopless := ⟨fun x h => h.1.ne rfl⟩ }
  have deg (v : V) : M.degree v = if c ∈ p.used v then 1 else 0 := by
    rw [← M.card_neighborFinset_eq_degree]
    split
    next hit =>
      have one : (M.neighborFinset v).card ≤ 1 := card_le_one.mpr (by
        intro x hx y hy
        have a := (M.mem_neighborFinset _ _).mp hx
        have b := (M.mem_neighborFinset _ _).mp hy
        exact p.proper v x y a.1 b.1 (a.2.trans b.2.symm))
      obtain ⟨x,hx,eq⟩ := mem_image.mp hit
      have pos : 0 < (M.neighborFinset v).card := card_pos.mpr
        ⟨x,(M.mem_neighborFinset _ _).mpr ⟨(K.mem_neighborFinset _ _).mp hx,eq⟩⟩
      omega
    next absent =>
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro w hw
      have a := (M.mem_neighborFinset _ _).mp hw
      exact absent (mem_image.mpr ⟨w,(K.mem_neighborFinset _ _).mpr a.1,a.2⟩)
  have total := M.sum_degrees_eq_twice_card_edges
  simp_rw [deg] at total
  rw [← card_filter] at total
  exact ⟨M.edgeFinset.card,by omega⟩

abbrev afterStars (G : SimpleGraph V) (U : Finset V) := G.comap (fun x : ↥Uᶜ => x.val)

private theorem afterStars_degree (G : SimpleGraph V) (U : Finset V) (x : ↥Uᶜ) :
    G.degree x.val = (touchingCenters G U).degree x.val + (afterStars G U).degree x := by
  classical
  let K := touchingCenters G U
  let H := afterStars G U
  have xu := mem_compl.mp x.property
  let e : G.neighborSet x.val ≃ K.neighborSet x.val ⊕ H.neighborSet x := {
    toFun := fun y => if hy : y.val ∈ U then .inl ⟨y.val,y.property,.inr hy⟩
      else .inr ⟨⟨y.val,mem_compl.mpr hy⟩,y.property⟩
    invFun := fun o => o.elim (fun y => ⟨y.val,y.property.1⟩) (fun y => ⟨y.val.val,y.property⟩)
    left_inv := fun y => by by_cases hy : y.val ∈ U <;> simp [hy]
    right_inv := by
      rintro (y | y)
      · have hy : y.val ∈ U := y.property.2.resolve_left xu
        simp [hy]
      · have hy : y.val.val ∉ U := mem_compl.mp y.val.property
        simp [hy] }
  simpa only [Fintype.card_sum,card_neighborSet_eq_degree,K,H] using Fintype.card_congr e

private theorem centers_exhaust {G : SimpleGraph V} {U : Finset V} {P : V → Finset C}
    (p : ListEdgeColoring (touchingCenters G U) P) (size : ∀ v, (P v).card = G.degree v)
    {x : V} (hx : x ∈ U) : p.free x = ∅ := by
  classical
  have eq : (touchingCenters G U).neighborFinset x = G.neighborFinset x := by
    ext w
    simp only [mem_neighborFinset]
    exact ⟨And.left,fun h => ⟨h,.inl hx⟩⟩
  have card := congrArg Finset.card eq
  simp only [card_neighborFinset_eq_degree] at card
  apply card_eq_zero.mp
  rw [p.free_card,size,card,Nat.sub_self]

/-- At a surviving vertex, the unserved requests equal its degree in the
induced graph. Columns remain even after deleting all the centers. -/
theorem residual_star_palettes {G : SimpleGraph V} {U : Finset V} {P : V → Finset C}
    (p : ListEdgeColoring (touchingCenters G U) P) (size : ∀ v, (P v).card = G.degree v)
    (even : ∀ c, Even ((univ.filter (fun v => c ∈ P v)).card)) :
    (∀ x : ↥Uᶜ, (p.free x.val).card = (afterStars G U).degree x) ∧
      ∀ c, Even ((univ.filter (fun x : ↥Uᶜ => c ∈ p.free x.val)).card) := by
  classical
  constructor
  · intro x
    rw [p.free_card,size,afterStars_degree G U x]
    omega
  intro c
  let all := univ.filter (fun v => c ∈ P v)
  let used := univ.filter (fun v => c ∈ p.used v)
  let left := univ.filter (fun v => c ∈ p.free v)
  have incl : used ⊆ all := fun v hv => mem_filter.mpr ⟨mem_univ _,p.used_subset v (mem_filter.mp hv).2⟩
  have rest : left = all \ used := by ext v; simp [left,all,used,ListEdgeColoring.free]
  have surv : (univ.filter (fun x : ↥Uᶜ => c ∈ p.free x.val)).map
      (⟨Subtype.val,Subtype.val_injective⟩ : ↥Uᶜ ↪ V) = left := by
    ext v
    constructor
    · intro h
      obtain ⟨x,hx,rfl⟩ := mem_map.mp h
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩
    · intro h
      have req := (mem_filter.mp h).2
      have out : v ∉ U := fun inside => notMem_empty c (centers_exhaust p size inside ▸ req)
      exact mem_map.mpr ⟨⟨v,mem_compl.mpr out⟩,mem_filter.mpr ⟨mem_univ _,req⟩,rfl⟩
  have ct := congrArg Finset.card surv
  rw [card_map,rest,card_sdiff_of_subset incl] at ct
  rw [ct]
  have first : Even all.card := even c
  have second : Even used.card := p.even_used c
  rw [Nat.even_iff] at first second ⊢
  omega

/-- Original row omissions increase by at most one per deleted center.
The same increase bounds each column because a center uses a color at most once. -/
theorem residual_star_omissions [Fintype C] {G : SimpleGraph V} {U : Finset V} {P : V → Finset C}
    (p : ListEdgeColoring (touchingCenters G U) P) :
    (∀ x : ↥Uᶜ, Fintype.card C - (p.free x.val).card ≤ Fintype.card C - (P x.val).card + U.card) ∧
      ∀ c, (univ.filter (fun x : ↥Uᶜ => c ∉ p.free x.val)).card ≤
        (univ.filter (fun v => c ∉ P v)).card + U.card := by
  classical
  let K := touchingCenters G U
  have nbr (v : V) (hv : v ∈ Uᶜ) : K.neighborFinset v ⊆ U := by
    intro w hw
    exact ((K.mem_neighborFinset v w).mp hw).2.resolve_left (mem_compl.mp hv)
  constructor
  · intro x
    have deg : K.degree x.val ≤ U.card := card_le_card (nbr _ x.property)
    rw [p.free_card]
    change Fintype.card C - ((P x.val).card - K.degree x.val) ≤ _
    omega
  intro c
  let A := univ.filter (fun v : ↥Uᶜ => c ∉ P v.val)
  let B := univ.filter (fun v : ↥Uᶜ => c ∈ p.used v.val)
  have sub : (univ.filter (fun v : ↥Uᶜ => c ∉ p.free v.val)) ⊆ A ∪ B := by
    intro w hw
    by_cases h : c ∈ P w.val
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,by
        by_contra absent
        exact (mem_filter.mp hw).2 (mem_sdiff.mpr ⟨h,absent⟩)⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)
  exact (card_le_card sub).trans ((card_union_le A B).trans (Nat.add_le_add (omitted_at_leaves P Uᶜ c)
    (previous_color_at_leaves p U Uᶜ nbr c)))

end Conformability
