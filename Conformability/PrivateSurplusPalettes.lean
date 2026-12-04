import Conformability.AssignReservedPrivate
import Conformability.FinitePaletteCompletion

/-! Exact even palettes from a linearly supported private surplus on one dense shore. -/

namespace Conformability

open SimpleGraph Finset
open scoped Classical
open private dropped_count from Conformability.AssignReservedPrivate

private theorem private_column_total {V C : Type*} [Fintype V] [Fintype C] (P : V → Finset C) :
    (∑ i, (univ.filter (fun v => i ∈ P v)).card) = ∑ v, (P v).card := by
  classical
  simp only [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  simp

/-- Step 1 of the large-deficiency assertion. The actual row surplus can
be deleted to leave exact even requests in the original dense core. The
column cost is the cap for the greedily colored positions plus two. -/
theorem private_surplus_palettes {V C : Type*} [Fintype V] [Fintype C] [Nonempty C] (J : SimpleGraph V)
    [DecidableRel J.Adj] (P : V → Finset C) (d : V → ℕ) (a b k l h : ℕ)
    (rows : ∀ v, (P v).card=J.degree v+d v) (dense : ∀ v, Fintype.card C-J.degree v ≤ a)
    (cm : ∀ i, (univ.filter (fun v => i ∉ P v)).card ≤ b) (enough : Fintype.card C ≤ ∑ v, d v)
    (many : h ≤ min (Fintype.card C) (univ.filter (fun v => 0<d v)).card)
    (choices : k+2*a ≤ Fintype.card C) (budget : ∑ v, d v ≤ k*l+Fintype.card C) (room : 6*a+(b+l)<h) :
    ∃ Q : V → Finset C, (∀ v, Q v ⊆ P v) ∧ (∀ v, (Q v).card=J.degree v) ∧
      (∀ i, Even ((univ.filter (fun v => i ∈ Q v)).card)) ∧ ∀ i, (univ.filter (fun v => i ∉ Q v)).card ≤ b+l+2 := by
  classical
  obtain ⟨r,rr,rs,rsupp⟩ := reserve_private_rows d (Fintype.card C) enough
  let u v := d v-r v
  have bal (v) : u v+r v=d v := Nat.sub_add_cancel (rr v)
  have lim (v) : d v ≤ a := by
    have := (P v).card_le_univ
    have := rows v
    have := dense v
    omega
  have usum : (∑ v, u v)+Fintype.card C=∑ v, d v := by
    rw [←rs,←sum_add_distrib]
    exact sum_congr rfl fun v _ => bal v
  obtain ⟨f,legal,cap⟩ := list_coloring_with_cap (privateConflicts u) (fun e => P e.1) k l (by
    intro e
    have low := private_conflict_degree u e
    have a₀ := lim e.1
    have b₀ := dense e.1
    have c₀ := rows e.1
    have := bal e.1
    omega) (by rw [private_position_count];omega)
  obtain ⟨R,sub,sz,columns⟩ := remove_private_colors P u f legal
  have exactR (v) : (R v).card=J.degree v+r v := by have := bal v;have := sz v;have := rows v;omega
  have bR (i) : (univ.filter (fun v => i ∉ R v)).card ≤ b+l := by
    have old := dropped_count (fun v => i ∈ P v)
    have new := dropped_count (fun v => i ∈ R v)
    have use : (requestClass (fun e => f e) i).card ≤ l :=
      (congrArg Finset.card (filter_congr_decidable _ _ _)).le.trans (cap i)
    have := columns i
    have := cm i
    omega
  have par : (∑ i, (univ.filter (fun v => i ∈ R v)).card)%2=Fintype.card C%2 := by
    rw [private_column_total]
    have eq := sum_congr (s₁ := (univ : Finset V)) rfl (fun v _ => exactR v)
    rw [sum_add_distrib,rs,J.sum_degrees_eq_twice_card_edges] at eq
    omega
  obtain ⟨Q,sub',final,even,thin⟩ := assign_reserved_private R r a (b+l) h rs
    (fun v => (rr v).trans (lim v)) (fun v => by have := exactR v; have := dense v; omega) bR (many.trans rsupp) room par
  exact ⟨Q,fun v => (sub' v).trans (sub v),fun v => by have := exactR v;have := final v;omega,even,thin⟩

end Conformability
