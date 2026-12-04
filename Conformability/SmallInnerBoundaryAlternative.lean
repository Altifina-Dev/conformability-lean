import Conformability.SmallInnerMove
import Conformability.SmallInnerOddTotal
import Conformability.SmallInnerEvenTotal

namespace Conformability

open SimpleGraph Finset
open scoped Classical
open private switch_card from Conformability.OneCoreBoundaryChoice

private theorem moved_shore_geometry {V : Type*} [Fintype V] [DecidableEq V] (S A T : Finset V)
    (dis : Disjoint S A) (move : T=S ∨ ∃ v, T=switchCore S v) :
    (T∩A).card≤1 ∧ (T∪A)ᶜ.card≤(S∪A)ᶜ.card+1 ∧ T.card≤S.card+1 := by
  classical
  rcases move with rfl|⟨v,rfl⟩
  · rw [disjoint_iff_inter_eq_empty.mp dis]; simp
  have within : switchCore S v ⊆ insert v S := by
    by_cases h : v∈S
    · rw [switchCore,ite_eq_left h]
      exact (erase_subset ..).trans (subset_insert ..)
    · simp [switchCore,h]
  have sub : switchCore S v∩A ⊆ {v} := by
    intro w hw
    obtain ⟨hit,ha⟩ := mem_inter.mp hw
    exact (mem_insert.mp (within hit)).elim mem_singleton.mpr (fun k => (disjoint_left.mp dis k ha).elim)
  have outs : (switchCore S v∪A)ᶜ ⊆ insert v (S∪A)ᶜ := by
    intro w hw
    by_cases wv : w=v
    · exact mem_insert.mpr (.inl wv)
    · apply mem_insert_of_mem
      have off := mem_compl.mp hw
      apply mem_compl.mpr
      intro hit
      obtain left|right := mem_union.mp hit
      · apply off (mem_union_left _ ?_)
        by_cases inside : v∈S
        · simpa only [switchCore,ite_eq_left inside,mem_erase] using And.intro wv left
        · simpa only [switchCore,ite_eq_right inside,mem_insert,wv,false_or] using left
      · exact off (mem_union_right _ right)
  refine ⟨(card_le_card sub).trans (card_singleton _).le,(card_le_card outs).trans (card_insert_le ..),?_⟩
  have near := switch_card S v
  omega

set_option maxHeartbeats 1300000 in
/-- Step 2 of the large-deficiency-on-one-core assertion, including the
optional one-vertex move. Both outcomes refer to the unmodified host. -/
theorem small_inner_boundary_alternative (τ : ℝ) (hp : 0<τ) :
    ∃ η : ℝ, 0<η ∧ ∃ N : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (S A : Finset V) (D a : ℕ), N≤D → (a+1:ℝ)≤η*D → (∀ v, G.degree v≤D) → Admissible G D →
      Fintype.card V+1≤2*D → Disjoint S A → D≤S.card+a → S.card≤D+a → (S∪A)ᶜ.card≤a →
      D≤A.card+a → A.card≤D+a → (∀ v∈A, D≤degreeInto G A v+a) →
      D+1≤∑ v∈A,(D-G.degree v) → τ*D≤((A.filter (fun v => G.degree v<D)).card:ℝ) →
      (∀ v, 2*boundaryLoad G D S v≤D) →
      let e := deficiency (G.induce (S : Set V)) D
      let p := shoreParityDemand D S.card
      Nonempty (TotalColoring G (D+1)) ∨
        ((Odd S.card → p<e ∧ ∀ v, 2*boundaryLoad G D S v ≤ e+p) ∧ (Even S.card → min p (D-2)<e)) := by
  obtain ⟨N₁,oddCase⟩ := small_inner_odd_total
  obtain ⟨ε,ep,N₂,evenCase⟩ := small_inner_even_total τ hp
  let η := min (ε/4) (1/100)
  refine ⟨η,lt_min (by positivity) (by norm_num),max N₁ N₂,?_⟩
  intro V _ _ G _ S A D a big tol cap adm order dis ls us exc la ua dense surplus many light
  classical
  have tiny : 100*(a+1)≤D := by
    have hh := tol.trans (mul_le_mul_of_nonneg_right (min_le_right (ε/4) _) (Nat.cast_nonneg D))
    exact_mod_cast (show 100*((a:ℝ)+1)≤D by linarith)
  have tol' : ((a+1:ℕ)+1:ℝ)≤ε*D := by
    have hh := tol.trans (mul_le_mul_of_nonneg_right (min_le_left (ε/4) (1/100)) (Nat.cast_nonneg D))
    push_cast; linarith
  obtain main|⟨odd,h⟩|⟨T,move,ev,long,small,room,slack⟩ := small_inner_move G D S cap (by omega) (by omega) light
  · exact .inr main
  · exact .inl (oddCase G D a S ((le_max_left ..).trans big) cap adm order (by omega) us odd h)
  · obtain ⟨inter,exterior,sz⟩ := moved_shore_geometry S A T dis move
    exact .inl (evenCase G T A D (a+1) ((le_max_right ..).trans big) tol' cap adm order long (by omega) ev
      small room slack inter (by omega) (by omega) (by omega) (fun v hv => (dense v hv).trans (by omega)) surplus many)

end Conformability
