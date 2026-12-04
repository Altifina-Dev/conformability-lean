import Conformability.TerminalMarkedTriples
import Conformability.TerminalThreeShore
import Conformability.TerminalSingletonTransfers

namespace Conformability
open SimpleGraph Finset
open scoped Classical
open private cls sz from Conformability.SeparatorSwap
open private weight from Conformability.TerminalPotential
open private protected_vertex from Conformability.TerminalThreeShore

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}

private theorem color_small_blocks {Y F : Finset V} (c : G.Coloring (Fin (D+1)))
    (i : Fin (D+1)) (K : Finset V) (ks : K ⊆ cls c i) (odd : K.card%2=1)
    (p d : ℕ) (hd : d=deficiency G D) (budget : Fintype.card V=K.card+D+2*p+d)
    (sub : F ⊆ Y) (fpos : 0<deficiency G D → F.Nonempty)
    (P : (Fin p ⊕ Fin d) → Finset V) (pdis : ∀ j k, j≠k → Disjoint (P j) (P k))
    (pind : ∀ j, ∀ v ∈ P j, ∀ w ∈ P j, ¬G.Adj v w)
    (away : ∀ j, Disjoint K (P j)) (trip : ∀ j, (P (Sum.inl j)).card=3)
    (pair : ∀ j, (P (Sum.inr j)).card=2) (safe : ∀ j, Disjoint F (P (Sum.inr j))) :
    ∃ (c' : G.Coloring (Fin (D+1))) (j₀ : Fin (D+1)), SaturatedSupported Y c' ∧
      cls c' j₀=K ∧ (∀ l, l≠j₀ → 1 ≤ sz c' l ∧ sz c' l≤3) ∧
      ∀ v, v ∉ K → (∀ j, v ∉ P j) → sz c' (c' v)=1 := by
  classical
  let J := Fin p ⊕ Fin d
  let U := Unit ⊕ J
  let blocks : U → Finset V := Sum.elim (fun _ => K) P
  have ds (j k : U) (jk : j≠k) : Disjoint (blocks j) (blocks k) := by
    rcases j with u|j <;> rcases k with v|k
    · exact False.elim (jk (congrArg Sum.inl (Subsingleton.elim u v)))
    · exact away k
    · exact (away j).symm
    · exact pdis j k (fun e => jk (congrArg Sum.inr e))
  have ind (j : U) (v : V) (hv : v ∈ blocks j) (w : V) (hw : w ∈ blocks j) : ¬G.Adj v w := by
    rcases j with u|j
    · exact fun edge => c.valid edge ((mem_filter.mp (ks hv)).2.trans (mem_filter.mp (ks hw)).2.symm)
    · exact pind j v hv w hw
  have count : Fintype.card V+Fintype.card U=D+1+∑ j, (blocks j).card := by
    simp [U,J,blocks,Fintype.sum_sum_type,trip,pair];omega
  obtain ⟨c',lab,fiber,single,eff⟩ := independent_blocks_and_singletons G blocks ds ind (D+1) count
  let j₀ := lab (.inl ())
  have sizes (j : U) : sz c' (lab j)=(blocks j).card := congrArg Finset.card (fiber j)
  have ss : sz c' j₀ = K.card := sizes (.inl ())
  have tri (j : Fin p) : sz c' (lab (.inr (.inl j)))=3 := (sizes _).trans (trip j)
  have par (j : Fin d) : sz c' (lab (.inr (.inr j)))=2 := (sizes _).trans (pair j)
  have sat : SaturatedSupported Y c' := by
    constructor
    · have cost := eff evenClassIndicator
      change (∑ l, evenClassIndicator (sz c' l)) = _ at cost
      have zero : evenClassIndicator K.card=0 := by simp [evenClassIndicator,odd]
      simpa [U,J,blocks,Fintype.sum_sum_type,trip,pair,zero,hd,evenClassIndicator,odd] using cost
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
          exact Finset.disjoint_left.mp (safe j) hy inClass
      · have unit : sz c' l=1 := single l existsLabel
        omega
  refine ⟨c',j₀,sat,fiber (.inl ()),?_,?_⟩
  · intro l ne
    by_cases inR : l ∈ Set.range lab
    · obtain ⟨u,rfl⟩ := inR
      rcases u with u|(j|j)
      · cases u;exact False.elim (ne rfl)
      · rw [tri];decide
      · rw [par];decide
    · rw [show sz c' l=1 from single l inR];decide
  · intro v vk vp
    apply single
    rintro ⟨j,hj⟩
    have mem : v ∈ univ.filter (fun w => c' w=lab j) := mem_filter.mpr ⟨mem_univ _,hj.symm⟩
    rw [fiber] at mem
    rcases j with u|j
    · exact vk mem
    · exact vp j mem

/-- After reserving at most two vertices, any unmarked reserved vertex
can receive a singleton label in an extremal coloring with the same large
class as a set. It consequently sees all but at most one source vertex. -/
theorem unmarked_source_neighbors {Y : Finset V} (c : G.Coloring (Fin (D+1)))
    (hc : ExtremalSaturated Y c) (i : Fin (D+1)) (odd : sz c i%2=1) (large : 5 ≤ sz c i)
    (A B : Finset V) (dis : Disjoint A B) (cover : A ∪ B=(cls c i)ᶜ)
    (anti : ∀ a ∈ A, ∀ b ∈ B, ¬G.Adj a b)
    (p d : ℕ) (hd : d=deficiency G D) (budget : Fintype.card V=sz c i+D+2*p+d)
    (e : Fin p × Bool ↪ V) (side : Fin p → Bool) (same : ∀ j b, e (j,b) ∈ cond (side j) B A)
    (non : ∀ j, ¬G.Adj (e (j,false)) (e (j,true)))
    (left : 2*p+d+2 ≤ A.card) (right : 2*p+d+2 ≤ B.card)
    (u : V) (uo : u ∈ A ∪ B) (um : u ∉ univ.map e) :
    sz c i ≤ (classNeighbors c u i).card+1 := by
  classical
  obtain ⟨F,sub,one,fpos⟩ := protected_vertex c hc.1
  let T := insert u F
  have tsize : T.card ≤ 2 := (card_insert_le _ _).trans (by omega)
  have le (b : Bool) : (univ.filter (fun j => side j=b)).card ≤ p := by
    simpa only [Fintype.card_fin] using card_le_univ (univ.filter (fun j => side j=b))
  obtain ⟨P,ds,ind,inAB,tri,pair,safety,avoids⟩ := extend_marked_nonedges G A B T dis anti p d e side same non
    (by have := le false;omega) (by have := le true;omega)
  have far (j) : Disjoint (cls c i) (P j) := Finset.disjoint_left.mpr
    fun w wi wp => (mem_compl.mp (cover ▸ inAB j wp)) wi
  obtain ⟨c',j,sat,src,tiny,single⟩ := color_small_blocks c i (cls c i) (fun _ h => h) odd p d hd
    budget sub fpos P ds ind far tri pair (fun j => (safety j).mono_left (subset_insert _ _))
  have size := congrArg Finset.card src
  change sz c' j=sz c i at size
  have lower := (terminal_potential_bound c hc.1 i).1
  have equality := (terminal_potential_bound c' sat j).2 (fun l h => (tiny l h).2)
  have w : weight c' j=weight c i := by
    change sz c' j+evenClassIndicator (sz c' j)=sz c i+evenClassIndicator (sz c i)
    rw [size]
  rw [w] at equality
  have cp : augmentedPotential c' ≤ augmentedPotential c := by omega
  have none : emptyClassCount c'=0 := by
    apply sum_eq_zero
    intro l _
    by_cases e : l=j
    · subst l;change (if sz c' j=0 then 1 else 0)=0;simp [size,show sz c i ≠ 0 by omega]
    · have pos := (tiny l e).1
      change (if sz c' l=0 then 1 else 0)=0
      simp [show sz c' l≠0 by omega]
  have opt : ExtremalSaturated Y c' := ⟨sat,fun alt legal =>
    ⟨cp.trans (hc.2 alt legal).1,fun _ => none ▸ Nat.zero_le _⟩⟩
  have oneU := single u (mem_compl.mp (cover ▸ uo)) (avoids u (mem_insert_self _ _) um)
  have bound := singleton_source_neighbors c' opt u (size ▸ large) oneU
  have eqN : classNeighbors c' u j = classNeighbors c u i := by
    ext v
    have eq := Finset.ext_iff.mp src v
    simp only [cls,mem_filter,mem_univ,true_and] at eq
    simp [classNeighbors,eq]
  rw [eqN] at bound
  exact size ▸ bound

end Conformability
