import Conformability.NameTwoCoreGroups
import Conformability.OuterTwoCoreGroups

/-! Legal vertex colors on the original two-core host from its physical boundary coloring. -/

namespace Conformability.PhysicalBoundaryData

open SimpleGraph Finset
open scoped Classical
open private splitDegree from Conformability.OddCorePreparation
open private filter_size from Conformability.PhysicalBoundaryLists

variable {S X : Type*} [Fintype S] [Fintype X] [Nonempty X]
    {G : SimpleGraph (S ⊕ X)} [DecidableRel G.Adj] {D k : ℕ} {A : Finset S} {B : Finset X} {O : Finset (Fin (D+1))}

set_option maxHeartbeats 800000 in
theorem physical_two_core_names (p : PhysicalBoundaryData G D A B O k) (P E : Finset (Fin (D+1)))
    (Z : Finset S) (Y : Finset X) (f : PrescribedShoreGroups (shoreGraph G) Z P E (fun s => p.ban (.inl s)))
    (t h : ℕ) (cap : ∀ v, G.degree v≤D) (order : Fintype.card X ≤ 2*(D+1)) (few : A.card+B.card≤h)
    (marked : Z.card+Y.card≤h) (small : 2*t≤D)
    (inner : ∀ v, 2*(D-(shoreGraph G).degree v)≤D) (outer : ∀ x, 2*(crossingAtOuter G x).card≤D)
    (lowIn : ∀ v ∉ Z, D-(shoreGraph G).degree v≤t) (lowOut : ∀ x ∉ Y, (crossingAtOuter G x).card≤t)
    (highOut : ∀ x ∈ Y, Y.card≤(crossingAtOuter G x).card)
    (room : 4*(t+h)+(2*k+h)+(D/2+h+(t+h))+P.card+E.card+h<D+1) :
    ∃ c : G.Coloring (Fin (D+1)), (∀ v, c v ∉ p.ban v) ∧
      (∀ i, boundaryGroupSize (fun v => c (.inl v)) i = if i ∈ P then 2 else if i ∈ E then 0 else 1) ∧
      ∀ i, boundaryGroupSize (fun x => c (.inr x)) i≤2 := by
  classical
  have maxX (x : X) := degree_outer_split G x
  obtain ⟨P',E',⟨g⟩⟩ := outer_two_core_groups (exteriorGraph G) D Y order
    (fun x => by have := maxX x;have := cap (.inr x);omega)
    (fun x hx => by have := maxX x;have := cap (.inr x);have := highOut x hx;omega)
  have cut (v : S) : (univ.filter (fun x => G.Adj (.inl v) (.inr x))).card ≤ D-(shoreGraph G).degree v := by
    have bd := splitDegree G v
    rw [Fintype.card_subtype] at bd
    have := cap (.inl v)
    exact (filter_size _ _ _ _).le.trans (by omega)
  have col (i : Fin (D+1)) := p.ban_columns i
  have colS (i : Fin (D+1)) : (univ.filter (fun v : S => i ∈ p.ban (.inl v))).card≤2*k+h := by
    apply le_trans _ ((col i).trans (by omega : 2*k+A.card+B.card≤2*k+h))
    exact card_le_card_of_injOn Sum.inl (fun x hx => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩) Sum.inl_injective.injOn
  have colX (i : Fin (D+1)) : (univ.filter (fun x : X => i ∈ p.ban (.inr x))).card≤2*k+h := by
    apply le_trans _ ((col i).trans (by omega : 2*k+A.card+B.card≤2*k+h))
    exact card_le_card_of_injOn Sum.inr (fun x hx => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩) Sum.inr_injective.injOn
  obtain ⟨c,left,right,cin,cout⟩ := name_two_core_groups G Z Y P E P' E' _ (fun x => p.ban (.inr x))
    f g (t+h) (D/2+h) (2*k+h) (by omega)
    (fun v => by have := (p.ban_inner v cap).1;have := inner v;omega)
    (fun x => by have := p.ban_outer x cap;have := outer x;omega)
    (fun v hv => by have := (p.ban_inner v cap).1;have := lowIn v hv;omega)
    (fun x hx => by have := p.ban_outer x cap;have := lowOut x hx;omega)
    (fun i => (filter_size _ _ _ _).le.trans (colS i)) (fun i => (filter_size _ _ _ _).le.trans (colX i))
    (fun v => (filter_size _ _ _ _).le.trans ((cut v).trans (by have := inner v;omega : _≤D/2+h)))
    (fun x => (filter_size _ _ _ _).le.trans ((crossing_inner_neighbors G x).le.trans (by have := outer x;omega : _≤D/2+h)))
    (fun v hv => (filter_size _ _ _ _).le.trans ((cut v).trans ((lowIn v hv).trans (Nat.le_add_right t h))))
    (fun x hx => (filter_size _ _ _ _).le.trans ((crossing_inner_neighbors G x).le.trans ((lowOut x hx).trans (Nat.le_add_right t h))))
    (by rw [Fintype.card_fin];omega)
  refine ⟨c,fun v => by cases v with | inl v => exact left v | inr x => exact right x,fun i => ?_,cout⟩
  by_cases ip : i ∈ P <;> by_cases ie : i ∈ E <;> simpa [ip,ie] using cin i

end Conformability.PhysicalBoundaryData
