import Conformability.TerminalRepacking

namespace Conformability
open SimpleGraph Finset
open scoped Classical
open private cls sz from Conformability.SeparatorSwap
open private weight from Conformability.TerminalPotential
open private protected_vertex from Conformability.TerminalThreeShore
open private color_small_blocks from Conformability.TerminalRepacking

private theorem insert_shore_mark {V : Type*} [Fintype V] {G : SimpleGraph V} (A B : Finset V)
    (p : ℕ) (e : Fin p × Bool ↪ V) (side : Fin p → Bool)
    (same : ∀ j b, e (j,b) ∈ cond (side j) B A)
    (non : ∀ j, ¬G.Adj (e (j,false)) (e (j,true)))
    (u v : V) (ua : u ∈ A) (va : v ∈ A) (uv : u ≠ v) (notEdge : ¬ G.Adj u v)
    (uf : u ∉ univ.map e) (vf : v ∉ univ.map e) :
    ∃ (e' : Fin (p+1) × Bool ↪ V) (side' : Fin (p+1) → Bool), side' 0=false ∧
      (∀ j b, e' (j,b) ∈ cond (side' j) B A) ∧ ∀ j, ¬G.Adj (e' (j,false)) (e' (j,true)) := by
  classical
  let row (b : Bool) := cond b v u
  let entry : Fin (p+1) × Bool → V := fun t => Fin.cases row (fun j b => e (j,b)) t.1 t.2
  have fresh (q : Fin p × Bool) (b : Bool) : e q ≠ row b := by
    have old : e q ∈ univ.map e := mem_map.mpr ⟨q,mem_univ _,rfl⟩
    cases b
    · change e q ≠ u;exact fun eq => uf (eq ▸ old)
    · change e q ≠ v;exact fun eq => vf (eq ▸ old)
  have inj : Function.Injective entry := by
    rintro ⟨i,b⟩ ⟨j,a⟩ eq
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => cases b <;> cases a <;> simp_all [entry,row,uv.symm]
      | succ j => exact False.elim (fresh (j,a) b eq.symm)
    | succ i =>
      cases j using Fin.cases with
      | zero => exact False.elim (fresh (i,b) a eq)
      | succ j =>
        have same' : (i,b)=(j,a) := e.injective eq
        cases same'
        rfl
  let f : Fin (p+1) × Bool ↪ V := ⟨entry,inj⟩
  let s : Fin (p+1) → Bool := Fin.cases false side
  refine ⟨f,s,rfl,?_,?_⟩
  · intro j b
    cases j using Fin.cases with
    | zero => cases b;exact ua;exact va
    | succ j => exact same j b
  · intro j
    cases j using Fin.cases with
    | zero => exact notEdge
    | succ j => exact non j

/-- An additional unmarked nonedge on the first shore would yield an
extra triple. The displayed one-vertex asymmetry in the room bounds
suffices to retain the parity-support witness. -/
theorem first_shore_unmarked_clique {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {D : ℕ} {Y : Finset V} (c : G.Coloring (Fin (D+1)))
    (hc : ExtremalSaturated Y c) (i : Fin (D+1)) (odd : sz c i%2=1) (large : 5 ≤ sz c i)
    (A B : Finset V) (dis : Disjoint A B) (cover : A ∪ B=(cls c i)ᶜ)
    (anti : ∀ a ∈ A, ∀ b ∈ B, ¬G.Adj a b)
    (p d : ℕ) (hd : d=deficiency G D) (budget : Fintype.card V=sz c i+D+2*p+d)
    (e : Fin p × Bool ↪ V) (side : Fin p → Bool) (same : ∀ j b, e (j,b) ∈ cond (side j) B A)
    (non : ∀ j, ¬G.Adj (e (j,false)) (e (j,true)))
    (left : 2*p+d+3 ≤ A.card) (right : 2*p+d+2 ≤ B.card) :
    ∀ u ∈ (A \ univ.map e), ∀ v ∈ (A \ univ.map e), u≠v → G.Adj u v := by
  classical
  intro u hu v hv uv
  by_contra no
  obtain ⟨ua,uf⟩ := mem_sdiff.mp hu
  obtain ⟨va,vf⟩ := mem_sdiff.mp hv
  obtain ⟨e',s',s0,same',non'⟩ := insert_shore_mark A B p e side same non u v ua va uv no uf vf
  obtain ⟨F,sub,one,fpos⟩ := protected_vertex c hc.1
  have ml : (univ.filter (fun j => s' j=false)).card ≤ p+1 := by
    simpa only [Fintype.card_fin] using card_le_univ (univ.filter (fun j => s' j=false))
  have mr : (univ.filter (fun j => s' j=true)).card ≤ p := by
    have inc : univ.filter (fun j => s' j=true) ⊆ univ.erase 0 := by
      intro j hj
      refine mem_erase.mpr ⟨?_,mem_univ _⟩
      intro eq
      have := (mem_filter.mp hj).2
      simp_all
    have t := card_le_card inc
    simpa using t
  obtain ⟨P,ds,ind,inAB,tri,pair,safety,_⟩ := extend_marked_nonedges G A B F dis anti (p+1) d e' s'
    same' non' (by omega) (by omega)
  let I := cls c i
  obtain ⟨R,rsub,r2⟩ := exists_subset_card_eq (show 2≤I.card by change 5≤I.card at large;omega)
  let K := I \ R
  have sK : K.card+2=sz c i := by
    have h := card_sdiff_add_card_eq_card rsub
    change K.card+R.card=sz c i at h
    rwa [r2] at h
  have ko : K.card%2=1 := by omega
  have far (j) : Disjoint K (P j) := Finset.disjoint_left.mpr
    fun w wi wp => (mem_compl.mp (cover ▸ inAB j wp)) (mem_sdiff.mp wi).1
  obtain ⟨c',j,sat,src,tiny,_⟩ := color_small_blocks c i K sdiff_subset ko (p+1) d hd
    (by omega) sub fpos P ds ind far tri pair safety
  have s := congrArg Finset.card src
  change sz c' j=K.card at s
  have lower := (terminal_potential_bound c hc.1 i).1
  have eq := (terminal_potential_bound c' sat j).2 (fun l h => (tiny l h).2)
  have old : weight c i=sz c i := by change sz c i+evenClassIndicator (sz c i)=_;simp [evenClassIndicator,odd]
  have new' : weight c' j=K.card := by
    change sz c' j+evenClassIndicator (sz c' j)=_
    simp [s,evenClassIndicator,ko]
  have opt := (hc.2 c' sat).1
  rw [old,←sK] at lower
  rw [new'] at eq
  nlinarith
end Conformability
