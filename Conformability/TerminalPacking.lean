import Conformability.TerminalPotential
import Conformability.Pairs

namespace Conformability
open SimpleGraph Finset
open scoped Classical

private abbrev blockSize {V : Type*} [Fintype V] {k : ℕ} (f : V → Fin k) (j : Fin k) :=
  (univ.filter (fun v => f v=j)).card

/-- Independently colored blocks with disjoint vertex sets extend to a proper
coloring by giving every unused vertex its own label. The formula evaluates
any additive statistic of the resulting color-class sizes. -/
theorem independent_blocks_and_singletons {V U : Type*} [Fintype V] [Fintype U]
    (G : SimpleGraph V) (P : U → Finset V)
    (dis : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (ind : ∀ i, ∀ x ∈ P i, ∀ y ∈ P i, ¬ G.Adj x y)
    (k : ℕ) (budget : Fintype.card V + Fintype.card U = k + ∑ i, (P i).card) :
    ∃ (c : G.Coloring (Fin k)) (label : U ↪ Fin k),
      (∀ i, univ.filter (fun v => c v=label i) = P i) ∧
      (∀ j, j ∉ Set.range label → blockSize (fun v => c v) j=1) ∧
      ∀ f : ℕ → ℕ, (∑ j, f (blockSize (fun v => c v) j)) =
        (∑ i, f (P i).card)+(k-Fintype.card U)*f 1 := by
  classical
  let used := univ.biUnion P
  let O := {v : V // v ∉ used}
  let L := U ⊕ O
  have membership (v : V) : v ∈ used ↔ ∃ i, v ∈ P i := by simp [used]
  have count : used.card = ∑ i, (P i).card :=
    card_biUnion (fun i _ j _ ij => dis i j ij)
  have out : Fintype.card O + used.card = Fintype.card V := by
    have eq : Fintype.card O = usedᶜ.card := by
      exact Fintype.card_congr (Equiv.subtypeEquivRight
        (fun v => show v ∉ used ↔ v ∈ usedᶜ from mem_compl.symm)) |>.trans (Fintype.card_coe _)
    rw [eq,card_compl]
    have := card_le_univ used
    omega
  have slots : Fintype.card L = k := by
    simp only [L,Fintype.card_sum];omega
  let e : L ≃ Fin k := Fintype.equivFinOfCardEq slots
  let lab : U ↪ Fin k := ⟨fun i => e (.inl i),fun _ _ h => Sum.inl.inj (e.injective h)⟩
  let owner (v : V) : L := if h : ∃ i, v ∈ P i then .inl h.choose
    else .inr ⟨v,fun hv => h ((membership v).mp hv)⟩
  have block (v : V) (i : U) : owner v = Sum.inl i ↔ v ∈ P i := by
    by_cases h : ∃ i, v ∈ P i
    · have eq : owner v=Sum.inl h.choose := by simp [owner,h]
      rw [eq,Sum.inl.injEq]
      exact ⟨fun eq => eq ▸ h.choose_spec,fun vi => by
        by_contra ne
        exact Finset.disjoint_left.mp (dis h.choose i ne) h.choose_spec vi⟩
    · have eq : owner v=Sum.inr ⟨v,fun hv => h ((membership v).mp hv)⟩ := by simp [owner,h]
      rw [eq]
      exact ⟨(fun no => by cases no),fun vi => False.elim (h ⟨i,vi⟩)⟩
  have single (v : V) (o : O) : owner v = Sum.inr o ↔ v = o.val := by
    by_cases h : ∃ i, v ∈ P i
    · have eq : owner v=Sum.inl h.choose := by simp [owner,h]
      rw [eq]
      exact ⟨(fun no => by cases no),fun ident => False.elim (o.property (ident ▸ (membership v).mpr h))⟩
    · have eq : owner v=Sum.inr ⟨v,fun hv => h ((membership v).mp hv)⟩ := by simp [owner,h]
      rw [eq,Sum.inr.injEq]
      exact ⟨fun e => congrArg Subtype.val e,fun e => Subtype.ext e⟩
  let c : G.Coloring (Fin k) := Coloring.mk (fun v => e (owner v)) (by
    intro x y xy eq
    have same := e.injective eq
    cases hx : owner x with
    | inl i => exact ind i x ((block x i).mp hx) y ((block y i).mp (same.symm.trans hx)) xy
    | inr o => exact xy.ne (((single x o).mp hx).trans ((single y o).mp (same.symm.trans hx)).symm))
  have fiber (i : U) : univ.filter (fun v => c v=lab i) = P i := by
    ext v
    simp only [mem_filter,mem_univ,true_and]
    change e (owner v)=e (.inl i) ↔ _
    exact e.injective.eq_iff.trans (block v i)
  have other (o : O) : univ.filter (fun v => c v=e (.inr o)) = {o.val} := by
    ext v
    simp only [mem_filter,mem_univ,true_and,mem_singleton]
    change e (owner v)=e (.inr o) ↔ _
    exact e.injective.eq_iff.trans (single v o)
  have card1 (o : O) : blockSize (fun v => c v) (e (.inr o)) = 1 :=
    (congrArg Finset.card (other o)).trans (card_singleton _)
  have cards (i : U) : blockSize (fun v => c v) (e (.inl i)) = (P i).card :=
    congrArg Finset.card (fiber i)
  refine ⟨c,lab,fiber,?_,?_⟩
  · intro j no
    obtain ⟨i|o,rfl⟩ := e.surjective j
    · exact False.elim (no ⟨i,rfl⟩)
    · exact card1 o
  · intro f
    rw [← e.sum_comp (fun j => f (blockSize (fun v => c v) j)),Fintype.sum_sum_type]
    simp only [cards,card1,sum_const,Nat.nsmul_eq_mul]
    have h : Fintype.card O = k-Fintype.card U := by
      simp only [L,Fintype.card_sum] at slots
      omega
    rw [card_univ,h]

end Conformability
