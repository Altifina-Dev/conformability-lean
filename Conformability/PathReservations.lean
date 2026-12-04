import Conformability.ParitySwitch
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! Switching the reserved labels at the endpoints of the crossing paths in §4.1.
A direct path uses the same label at both ends. A path through an exceptional
vertex uses the two opposite labels, in either orientation. -/

namespace Conformability

open Finset SimpleGraph
open scoped Classical

variable {C V : Type*} [Fintype V] [DecidableEq C] [DecidableEq V]

/-- At each endpoint remove the labels supplied there by the selected paths. -/
noncomputable def afterPaths {I : Type*} [Fintype I] (P : V → Finset C)
    (endpoint : I → V) (label : I → C) (v : V) : Finset C :=
  P v \ ((univ.filter fun e => endpoint e = v).image label)

/-- The number of requests which disappear is exactly the number of paths
supplying the color, even when several paths end at the same vertex. -/
theorem requests_after_paths {I : Type*} [Fintype I] (P : V → Finset C)
    (endpoint : I → V) (label : I → C)
    (available : ∀ e, label e ∈ P (endpoint e))
    (distinct : ∀ e f, endpoint e = endpoint f → label e = label f → e = f) (c : C) :
    (univ.filter fun v => c ∈ afterPaths P endpoint label v).card +
      (univ.filter fun e => label e = c).card = (univ.filter fun v => c ∈ P v).card := by
  classical
  let paths := univ.filter fun e => label e = c
  let covered := paths.image endpoint
  let before := univ.filter fun v => c ∈ P v
  have membership (v : V) : v ∈ covered ↔ ∃ e, endpoint e = v ∧ label e = c := by
    simp [covered, paths, and_comm]
  have sub : covered ⊆ before := by
    intro v hv
    obtain ⟨e, rfl, hc⟩ := (membership v).mp hv
    exact mem_filter.mpr ⟨mem_univ _, hc ▸ available e⟩
  have eq : (univ.filter fun v => c ∈ afterPaths P endpoint label v) = before \ covered := by
    ext v
    simp [afterPaths, before, membership]
  have card : covered.card = paths.card := card_image_of_injOn (by
    intro e he f hf h
    apply distinct e f h
    exact (mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm)
  rw [eq, ← show covered.card = (univ.filter fun e => label e = c).card from card]
  exact card_sdiff_add_card_eq_card sub

/-- A path is indexed by the edge joining its two reserved colors. -/
structure PathLabels (T : SimpleGraph C) where
  first : T.edgeSet → C
  second : T.edgeSet → C
  edge_eq : ∀ e, s(first e, second e) = e.val

namespace PathLabels

variable {T : SimpleGraph C} (L : PathLabels T)

omit [DecidableEq C] in
theorem endpoints_ne (e : T.edgeSet) : L.first e ≠ L.second e := by
  have h := e.property
  rw [← L.edge_eq e] at h
  exact SimpleGraph.Adj.ne h

/-- Value of the label at one end after choosing orientations. -/
def supplied (reverse : T.edgeSet → Bool) (e : T.edgeSet) : C :=
  if reverse e then L.second e else L.first e

omit [DecidableEq C] in
theorem supplied_mem (r : T.edgeSet → Bool) (e : T.edgeSet) :
    L.supplied r e ∈ (e.val : Sym2 C) := by
  rw [← L.edge_eq e]
  cases h : r e <;> simp [supplied, h]

variable [Fintype C] [DecidableRel T.Adj]

private theorem column_change (r flip : T.edgeSet → Bool) (c : C) :
    (((univ.filter fun e => L.supplied (fun i => xor (r i) (flip i)) e = c).card : ℕ) :
        ZMod 2) =
      ((univ.filter fun e => L.supplied r e = c).card : ZMod 2) +
        switchEffect T (fun e => if flip e then 1 else 0) c := by
  classical
  simp only [card_eq_sum_ones, sum_filter, Nat.cast_sum]
  unfold switchEffect
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  rw [← L.edge_eq e]
  have ne := L.endpoints_ne e
  by_cases a : L.first e = c <;> by_cases b : L.second e = c <;>
    cases h : r e <;> cases f : flip e <;>
      simp [supplied, h, f, a, b, Sym2.mem_iff, eq_comm (a := c)] <;> aesop

/-- Distinct paths which end at the same vertex share no available label. -/
def Separated {W : Type*} (endpoint : T.edgeSet → W) : Prop :=
  ∀ e f, endpoint e = endpoint f → ∀ c ∈ (e.val : Sym2 C), c ∈ (f.val : Sym2 C) → e = f

/-- Column parities change by the incidence vector of the chosen switches. -/
theorem switch_endpoint_requests (P : V → Finset C) (endpoint : T.edgeSet → V)
    (reserved : ∀ e, ∀ c ∈ (e.val : Sym2 C), c ∈ P (endpoint e))
    (separate : Separated endpoint) (r flip : T.edgeSet → Bool) (c : C) :
    ((univ.filter fun v => c ∈ afterPaths P endpoint
        (L.supplied (fun e => xor (r e) (flip e))) v).card : ZMod 2) =
      ((univ.filter fun v => c ∈ afterPaths P endpoint (L.supplied r) v).card : ZMod 2) +
        switchEffect T (fun e => if flip e then 1 else 0) c := by
  classical
  have counts (s : T.edgeSet → Bool) :=
    requests_after_paths P endpoint (L.supplied s)
      (fun e => reserved e _ (L.supplied_mem s e))
      (fun e f h k => separate e f h _ (L.supplied_mem s e) (k ▸ L.supplied_mem s f)) c
  have old := congrArg (Nat.cast : ℕ → ZMod 2) (counts r)
  have new := congrArg (Nat.cast : ℕ → ZMod 2) (counts (fun e => xor (r e) (flip e)))
  simp only [Nat.cast_add] at old new
  rw [L.column_change r flip c, ← old] at new
  let d := switchEffect T (fun e => if flip e then 1 else 0) c
  have remove {x k y : ZMod 2} (h : x + (k + d) = y + k) : x = y + d := by
    have h' : x + d = y := add_right_cancel (b := k) (by rwa [add_assoc, add_comm d k])
    simpa [sub_eq_add_neg, ZMod.neg_eq_self_mod_two] using (eq_sub_of_add_eq h')
  exact remove new

omit [Fintype V] in
/-- Reversing paths preserves the number of available labels at each vertex. -/
theorem row_size_after_paths (P : V → Finset C) (endpoint : T.edgeSet → V)
    (reserved : ∀ e, ∀ c ∈ (e.val : Sym2 C), c ∈ P (endpoint e))
    (separate : Separated endpoint) (r : T.edgeSet → Bool) (v : V) :
    (afterPaths P endpoint (L.supplied r) v).card =
      (P v).card - (univ.filter fun e => endpoint e = v).card := by
  classical
  let I := univ.filter fun e => endpoint e = v
  have sub : I.image (L.supplied r) ⊆ P v := by
    intro c hc
    obtain ⟨e, he, rfl⟩ := mem_image.mp hc
    rw [← (mem_filter.mp he).2]
    exact reserved e _ (L.supplied_mem r e)
  have size : (I.image (L.supplied r)).card = I.card := card_image_of_injOn (by
    intro e he f hf h
    exact separate e f ((mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm) _
      (L.supplied_mem r e) (h ▸ L.supplied_mem r f))
  exact (card_sdiff_of_subset sub).trans (congrArg (fun k => (P v).card - k) size)

end PathLabels

/-- Palettes before assigning the path labels at one core. Other already
colored edges and the vertex colors have been removed from these palettes. -/
structure ReservedShore (T : SimpleGraph C) (V : Type*) where
  palette : V → Finset C
  endpoint : T.edgeSet → V
  reserved : ∀ e, ∀ c ∈ (e.val : Sym2 C), c ∈ palette (endpoint e)
  separated : PathLabels.Separated endpoint

namespace ReservedShore

variable [Fintype C] {T : SimpleGraph C} [DecidableRel T.Adj]

noncomputable def remaining (S : ReservedShore T V) (L : PathLabels T)
    (r : T.edgeSet → Bool) := afterPaths S.palette S.endpoint (L.supplied r)

noncomputable def demand (P : V → Finset C) (c : C) : ℕ := (univ.filter fun v => c ∈ P v).card

omit [DecidableEq V] in
private theorem demand_sum (P : V → Finset C) : ∑ c, demand P c = ∑ v, (P v).card := by
  classical
  simp only [demand, card_eq_sum_ones, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  rw [← sum_filter]
  simp

/-- The selected orientations preserve exact palettes and make every color's
remaining demand even on each core. The two orientations supplied at the start
may agree on a direct path and differ on a path having an internal vertex. -/
theorem make_both_shores_even {W : Type*} [Fintype W] [DecidableEq W]
    (L : PathLabels T) (connected : T.Connected) (A : ReservedShore T V) (B : ReservedShore T W)
    (GA : SimpleGraph V) [DecidableRel GA.Adj] (GB : SimpleGraph W) [DecidableRel GB.Adj]
    (a b : T.edgeSet → Bool)
    (exactA : ∀ v, (A.remaining L a v).card = GA.degree v)
    (exactB : ∀ w, (B.remaining L b w).card = GB.degree w)
    (global : ∀ c, Even (demand (A.remaining L a) c + demand (B.remaining L b) c)) :
    ∃ flip : T.edgeSet → Bool,
      let a' := fun e => xor (a e) (flip e)
      let b' := fun e => xor (b e) (flip e)
      (∀ v, (A.remaining L a' v).card = GA.degree v) ∧
      (∀ w, (B.remaining L b' w).card = GB.degree w) ∧
      ∀ c, Even (demand (A.remaining L a') c) ∧ Even (demand (B.remaining L b') c) := by
  classical
  let oddA (c : C) : ZMod 2 := demand (A.remaining L a) c
  have total : ∑ c, oddA c = 0 := by
    simp only [oddA, ← Nat.cast_sum, demand_sum, exactA, GA.sum_degrees_eq_twice_card_edges,
      Nat.cast_mul, Nat.cast_ofNat]
    rw [show (2 : ZMod 2) = 0 by decide, zero_mul]
  obtain ⟨f, hf⟩ := correct_parities_on_colors T connected oddA total
  let flip (e : T.edgeSet) : Bool := decide (f e = 1)
  have flag : (fun e => if flip e then (1 : ZMod 2) else 0) = f := by
    funext e
    have choices : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases choices (f e) with h | h <;> simp [flip, h]
  refine ⟨flip, ?_, ?_, ?_⟩
  · intro v
    rw [← exactA v]
    exact (L.row_size_after_paths A.palette A.endpoint A.reserved A.separated _ _).trans
      (L.row_size_after_paths A.palette A.endpoint A.reserved A.separated _ _).symm
  · intro w
    rw [← exactB w]
    exact (L.row_size_after_paths B.palette B.endpoint B.reserved B.separated _ _).trans
      (L.row_size_after_paths B.palette B.endpoint B.reserved B.separated _ _).symm
  · intro c
    have ha := L.switch_endpoint_requests A.palette A.endpoint A.reserved A.separated a flip c
    have hb := L.switch_endpoint_requests B.palette B.endpoint B.reserved B.separated b flip c
    rw [flag, hf] at ha hb
    have twice (x : ZMod 2) : x + x = 0 := by
      conv_lhs => rhs; rw [← ZMod.neg_eq_self_mod_two x]
      exact add_neg_cancel x
    have zero_iff (n : ℕ) : (n : ZMod 2) = 0 ↔ Even n :=
      (ZMod.natCast_eq_zero_iff n 2).trans even_iff_two_dvd.symm
    have ab := (zero_iff _).mpr (global c)
    rw [Nat.cast_add, add_comm] at ab
    constructor
    · exact (zero_iff _).mp (ha.trans (twice _))
    · exact (zero_iff _).mp (hb.trans ab)

end ReservedShore

end Conformability
