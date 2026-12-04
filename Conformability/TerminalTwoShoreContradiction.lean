import Conformability.TerminalCliqueBound
import Conformability.TerminalZeroMarks
import Conformability.TerminalMarking

namespace Conformability
open SimpleGraph Finset
open scoped Classical
open private cls sz from Conformability.SeparatorSwap
open private outside_pair_budget from Conformability.TerminalComponents
open private component_closed from Conformability.SecondClassCells

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}

omit [DecidableRel G.Adj] in
private theorem residual_order_odd {Z : Finset V} (C : (requestGraph G Z ∅).ConnectedComponent)
    (odd : Odd C.supp.ncard) : Odd (residualComponentVertices Z ∅ C).card := by
  classical
  unfold residualComponentVertices
  rw [card_image_of_injective _ Subtype.val_injective,←Set.ncard_eq_toFinset_card']
  exact odd

/-- The two-odd-component alternative is impossible for an extremal coloring
under the degree and order hypotheses. This is the final marked-pair count
in the proof of the large-color matching theorem. -/
theorem terminal_two_odd_components_impossible {Y : Finset V} (c : G.Coloring (Fin (D+1)))
    (hc : ExtremalSaturated Y c) (i : Fin (D+1)) (large : 5 ≤ sz c i) (id : sz c i ≤ D)
    (odd : sz c i%2=1) (oddN : Odd (Fintype.card V)) (cap : ∀ v, G.degree v ≤ D)
    (order : Fintype.card V+1 ≤ 2*D) (room : D+1+deficiency G D ≤ Fintype.card V)
    (two : Nat.card (requestGraph G (cls c i) ∅).ConnectedComponent=2)
    (odds : (requestGraph G (cls c i) ∅).oddComponents.ncard=2)
    (ample : ∀ C : (requestGraph G (cls c i) ∅).ConnectedComponent,
      D-sz c i<(residualComponentVertices (cls c i) ∅ C).card) : False := by
  classical
  let I := cls c i
  let K := requestGraph G I ∅
  let _ : Fintype K.ConnectedComponent := Fintype.ofFinite _
  let cell (C : K.ConnectedComponent) := residualComponentVertices I ∅ C
  have two' : (univ : Finset K.ConnectedComponent).card=2 := by rwa [card_univ,←Nat.card_eq_fintype_card]
  obtain ⟨L,R,lr,alls⟩ := card_eq_two.mp two'
  let A := cell L
  let B := cell R
  obtain ⟨part,dpart,covers⟩ := component_cells_partition (G := G) I ∅
  have dis : Disjoint A B := dpart L R lr
  have cover : A ∪ B=Iᶜ := by
    apply subset_antisymm (union_subset (part L).2 (part R).2)
    intro w hw
    obtain ⟨C,cw⟩ := covers w hw
    have mem : C ∈ ({L,R} : Finset K.ConnectedComponent) := alls ▸ mem_univ C
    rcases (show C=L ∨ C=R by simpa using mem) with rfl|rfl
    · exact mem_union_left _ cw
    · exact mem_union_right _ cw
  have anti (a : V) (ha : a∈A) (b : V) (hb : b∈B) : ¬G.Adj a b := by
    intro e
    have nb := mem_compl.mp ((part R).2 hb)
    exact Finset.disjoint_left.mp dis (component_closed ha nb e (by simp)) hb
  have allOdd : K.oddComponents=Set.univ := Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
    (by rw [Set.ncard_univ,two,odds])
  have cellOdd (C : K.ConnectedComponent) : Odd (cell C).card := by
    apply residual_order_odd
    exact (show C ∈ K.oddComponents from allOdd ▸ Set.mem_univ _)
  let d := deficiency G D
  let k := D-I.card
  let Γ := 2*D-Fintype.card V
  have gamma : Fintype.card V+Γ=2*D := by dsimp [Γ];omega
  have posG : 1≤Γ := by dsimp [Γ];omega
  obtain ⟨p,budget⟩ := outside_pair_budget c hc room i odd
  change Fintype.card V=I.card+D+2*p+d at budget
  have ka : k+1≤A.card := ample L
  have kb : k+1≤B.card := ample R
  have kg : k=2*p+d+Γ := by dsimp [k];omega
  obtain ⟨e,edge⟩ := terminal_marked_pairs c hc.1 i A B dis cover p budget
  let M := univ.map e
  have mc : M.card=2*p := by simp [M,Fintype.card_prod,Nat.mul_comm]
  let s (j : Fin p) := decide (e (j,false)∈B)
  have where' (j : Fin p) (b : Bool) : e (j,b) ∈ cond (s j) B A := by
    rcases (edge j).2 with allA|allB
    · have nb : e (j,false) ∉ B := fun h => Finset.disjoint_left.mp dis (allA false) h
      simpa [s,nb] using allA b
    · simpa [s,allB false] using allB b
  have non (j : Fin p) := (edge j).1
  have sub : M ⊆ A ∪ B := by
    intro v hv
    obtain ⟨⟨j,b⟩,_,rfl⟩ := mem_map.mp hv
    exact (edge j).2.elim (fun h => mem_union_left _ (h b)) (fun h => mem_union_right _ (h b))
  have neigh (v : V) (hv : v∈(A ∪ B) \ M) : I.card≤(classNeighbors c v i).card+1 :=
    unmarked_source_neighbors c hc i odd large A B dis cover anti p d rfl budget e s where' non
      (by omega) (by omega) v (mem_sdiff.mp hv).1 (mem_sdiff.mp hv).2
  have clA (size : 2*p+d+3≤A.card) := first_shore_unmarked_clique c hc i odd large A B dis cover anti
    p d rfl budget e s where' non size (by omega)
  have clB (size : 2*p+d+3≤B.card) := first_shore_unmarked_clique c hc i odd large B A dis.symm
    (by rwa [union_comm]) (fun x hx y hy ep => anti y hy x hx ep.symm) p d rfl budget e (fun j => !(s j))
    (fun j b => by cases h : s j <;> simpa [h] using where' j b) non size (by omega)
  let U := A \ M
  let T := B \ M
  have ua : U.card≤A.card := card_le_card sdiff_subset
  have tb : T.card≤B.card := card_le_card sdiff_subset
  have aNeigh (v : V) (hv : v∈U) := neigh v (mem_sdiff.mpr ⟨mem_union_left _ (mem_sdiff.mp hv).1,(mem_sdiff.mp hv).2⟩)
  have bNeigh (v : V) (hv : v∈T) := neigh v (mem_sdiff.mpr ⟨mem_union_right _ (mem_sdiff.mp hv).1,(mem_sdiff.mp hv).2⟩)
  obtain ⟨uMax,uEq⟩ := terminal_unmarked_component_bound c i cap L U sdiff_subset aNeigh
    (fun size => clA (by change k+2≤U.card at size;omega))
  obtain ⟨tMax,tEq⟩ := terminal_unmarked_component_bound c i cap R T sdiff_subset bNeigh
    (fun size => clB (by change k+2≤T.card at size;omega))
  change U.card≤k+2 at uMax
  change T.card≤k+2 at tMax
  by_cases zero : p=0
  · have em : M=∅ := card_eq_zero.mp (by omega)
    have aEq : U=A := by simp [U,em]
    have bEq : T=B := by simp [T,em]
    have aMax := aEq ▸ uMax
    have bMax := bEq ▸ tMax
    have finish := terminal_zero_marks_impossible c i large id odd oddN cap A B dis cover anti (cellOdd L) (cellOdd R)
      ⟨ka,aMax⟩ ⟨kb,bMax⟩
      (fun h x hx y hy ne => clA (by change A.card=k+2 at h;omega) x (show x∈U from aEq ▸ hx)
        y (show y∈U from aEq ▸ hy) ne)
      (fun h x hx y hy ne => clB (by change B.card=k+2 at h;omega) x (show x∈T from bEq ▸ hx)
        y (show y∈T from bEq ▸ hy) ne)
      (fun v hv => neigh v (mem_sdiff.mpr ⟨hv,by simp [em]⟩))
      (by change Fintype.card V=I.card+D+d;omega)
    exact finish
  have ud : Disjoint U T := dis.mono sdiff_subset sdiff_subset
  have parts : U ∪ T=(A ∪ B) \ M := by ext v;simp [U,T,or_and_right]
  have patch := card_union_of_disjoint ud
  rw [parts] at patch
  have residual := card_sdiff_add_card_eq_card sub
  have wsize : (A ∪ B).card+I.card=Fintype.card V := by
    rw [cover,card_compl];exact Nat.sub_add_cancel (card_le_univ I)
  have count : ((A ∪ B) \ M).card=D+d := by omega
  have limit : D+d≤2*k+3 := by
    by_contra! h
    have eq1 : U=A := uEq (by change U.card=k+2;omega)
    have eq2 : T=B := tEq (by change T.card=k+2;omega)
    obtain ⟨v,hv⟩ := card_pos.mp (show 0<M.card by omega)
    rcases mem_union.mp (sub hv) with a|b
    · exact (mem_sdiff.mp (show v∈U from eq1 ▸ a)).2 hv
    · exact (mem_sdiff.mp (show v∈T from eq2 ▸ b)).2 hv
  have mate (v : V) (hv : v∈M) : ∃ w, v≠w ∧ ¬G.Adj v w ∧ (v∈A ∧ w∈A ∨ v∈B ∧ w∈B) := by
    obtain ⟨⟨j,b⟩,_,rfl⟩ := mem_map.mp hv
    refine ⟨e (j,!b),?_,?_,?_⟩
    · intro ident
      have eq := congrArg Prod.snd (e.injective ident)
      cases b <;> simp at eq
    · cases b;exact non j;exact fun edge' => non j edge'.symm
    · exact (edge j).2.elim (fun h => Or.inl ⟨h b,h (!b)⟩) (fun h => Or.inr ⟨h b,h (!b)⟩)
  have charge := terminal_opposite_pair_charge c i (by omega) cap A B M dis cover anti sub
    (by omega) (by omega) mate neigh Γ gamma
  rw [count,mc] at charge
  change (I.card-1)*(D+d)+2*p*(Γ+4)≤I.card*D+d at charge
  have pred : I.card-1+1=I.card := by change 5≤I.card at large;omega
  have big := Nat.mul_le_mul_right d (show 3≤I.card by change 5≤I.card at large;omega)
  have pp := Nat.mul_le_mul_right (2*Γ+4) (show 1≤p by omega)
  nlinarith only [charge,pred,limit,kg,big,pp,zero]

end Conformability
