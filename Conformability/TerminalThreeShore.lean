import Conformability.TerminalTriples
import Conformability.SeparatorSwap

namespace Conformability
open SimpleGraph Finset
open scoped Classical
open private cls sz from Conformability.SeparatorSwap
open private weight from Conformability.TerminalPotential
open private blockSize from Conformability.TerminalPacking

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}

private theorem protected_vertex {Y : Finset V} (c : G.Coloring (Fin (D+1)))
    (hc : SaturatedSupported Y c) :
    ∃ F ⊆ Y, F.card ≤ 1 ∧ (0 < deficiency G D → F.Nonempty) := by
  classical
  by_cases h : Y.Nonempty
  · obtain ⟨v,hv⟩ := h
    exact ⟨{v},singleton_subset_iff.mpr hv,by simp,fun _ => singleton_nonempty v⟩
  have none (l : Fin (D+1)) : evenClassIndicator (sz c l)=0 := by
    by_cases par : sz c l%2=0
    · obtain ⟨y,hy,_⟩ := hc.2 l par
      exact False.elim (h ⟨y,hy⟩)
    · unfold evenClassIndicator;omega
  have d0 : deficiency G D=0 := hc.1.symm.trans (sum_eq_zero (fun l _ => none l))
  exact ⟨∅,empty_subset _,by simp,fun e => False.elim (by omega)⟩

/-- Three disjoint anticomplete regions outside an odd large color permit
one extra independent triple. The coloring uses the exact number of labels
and retains support for every even class, contradicting extremality. -/
theorem no_three_ample_shores {Y : Finset V} (c : G.Coloring (Fin (D+1)))
    (hc : ExtremalSaturated Y c) (i : Fin (D+1)) (large : 5 ≤ sz c i) (odd : sz c i%2=1)
    (A B C : Finset V) (q : ℕ) (d : ℕ) (hd : d=deficiency G D)
    (balance : Fintype.card V+2=sz c i+D+2*q+d)
    (ab : Disjoint A B) (ac : Disjoint A C) (bc : Disjoint B C)
    (ai : Disjoint (cls c i) (A ∪ B ∪ C))
    (abEdge : ∀ a ∈ A, ∀ b ∈ B, ¬G.Adj a b)
    (acEdge : ∀ a ∈ A, ∀ z ∈ C, ¬G.Adj a z)
    (bcEdge : ∀ b ∈ B, ∀ z ∈ C, ¬G.Adj b z)
    (left : q+d+1≤A.card) (right : q+d+1≤B.card) (third : q+1≤C.card) : False := by
  classical
  let I := cls c i
  obtain ⟨F,sub,one,fpos⟩ := protected_vertex c hc.1
  obtain ⟨P,pdis,pind,pout,trip,pair⟩ := independent_triples_and_pairs G A B C F q d ab ac bc
    abEdge acEdge bcEdge (by omega) (by omega) (by omega)
  obtain ⟨R,rsub,rsize⟩ := exists_subset_card_eq (show 2≤I.card by change 5≤I.card at large;omega)
  let K := I \ R
  have ks : K.card+2=sz c i := by
    have := card_sdiff_add_card_eq_card rsub
    change K.card+R.card=sz c i at this
    rwa [rsize] at this
  have ko : K.card%2=1 := by omega
  let J := Fin q ⊕ Fin d
  let U := Unit ⊕ J
  let blocks : U → Finset V := Sum.elim (fun _ => K) P
  have away (j : J) : Disjoint K (P j) := by
    apply ai.mono (sdiff_subset) _
    exact fun v hv => (mem_sdiff.mp (pout j hv)).1
  have ds (j k : U) (jk : j≠k) : Disjoint (blocks j) (blocks k) := by
    rcases j with u|j <;> rcases k with v|k
    · exact False.elim (jk (congrArg Sum.inl (Subsingleton.elim u v)))
    · exact away k
    · exact (away j).symm
    · exact pdis j k (fun e => jk (congrArg Sum.inr e))
  have independent (j : U) (v : V) (hv : v ∈ blocks j) (w : V) (hw : w ∈ blocks j) : ¬G.Adj v w := by
    rcases j with u|j
    · have vi := (mem_filter.mp (mem_sdiff.mp hv).1).2
      have wi := (mem_filter.mp (mem_sdiff.mp hw).1).2
      exact fun e => c.valid e (vi.trans wi.symm)
    · exact pind j v hv w hw
  have budget : Fintype.card V + Fintype.card U = (D+1) + ∑ j, (blocks j).card := by
    simp [U,J,blocks,Fintype.sum_sum_type,trip,pair]
    omega
  obtain ⟨c',lab,fiber,single,eff⟩ := independent_blocks_and_singletons G blocks ds independent (D+1) budget
  let j₀ := lab (.inl ())
  have sizes (j : U) : sz c' (lab j)=(blocks j).card := congrArg Finset.card (fiber j)
  have ss : sz c' j₀ = K.card := sizes (.inl ())
  have tri (j : Fin q) : sz c' (lab (.inr (.inl j)))=3 := (sizes _).trans (trip j)
  have par (j : Fin d) : sz c' (lab (.inr (.inr j)))=2 := (sizes _).trans (pair j)
  have sat : SaturatedSupported Y c' := by
    constructor
    · have cost := eff evenClassIndicator
      change (∑ l, evenClassIndicator (sz c' l)) = _ at cost
      have zero : evenClassIndicator K.card = 0 := by simp [evenClassIndicator,ko]
      simpa [U,J,blocks,Fintype.sum_sum_type,trip,pair,zero,hd,evenClassIndicator,ko] using cost
    · intro l even
      change sz c' l%2=0 at even
      by_cases existsLabel : l ∈ Set.range lab
      · obtain ⟨u,rfl⟩ := existsLabel
        rcases u with u|(j|j)
        · cases u;change sz c' j₀%2=0 at even;omega
        · rw [tri] at even;omega
        · obtain ⟨y,hy⟩ := fpos (hd ▸ (show 0<d from Nat.zero_lt_of_lt j.isLt))
          refine ⟨y,sub hy,?_⟩
          intro yl
          have inClass : y ∈ univ.filter (fun v => c' v=lab (.inr (.inr j))) :=
            mem_filter.mpr ⟨mem_univ _,yl⟩
          rw [fiber] at inClass
          exact (mem_sdiff.mp (pout (.inr j) inClass)).2 hy
      · have unit : sz c' l=1 := single l existsLabel
        omega
  have tiny (l : Fin (D+1)) (ne : l≠j₀) : sz c' l≤3 := by
    by_cases inR : l ∈ Set.range lab
    · obtain ⟨u,rfl⟩ := inR
      rcases u with u|(j|j)
      · cases u;exact False.elim (ne rfl)
      · exact (tri j).le
      · rw [par];decide
    · exact (show sz c' l=1 from single l inR).le.trans (by decide)
  have lower := (terminal_potential_bound c hc.1 i).1
  have eq := (terminal_potential_bound c' sat j₀).2 tiny
  have source : weight c i=sz c i := by simp [weight,evenClassIndicator,odd]
  have target : weight c' j₀=K.card := by
    change sz c' j₀+evenClassIndicator (sz c' j₀)=K.card
    simp [ss,evenClassIndicator,ko]
  have opt := (hc.2 c' sat).1
  rw [source,←ks] at lower
  rw [target] at eq
  nlinarith
end Conformability
