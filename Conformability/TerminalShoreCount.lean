import Conformability.TerminalSingletonTransfers

namespace Conformability
open SimpleGraph Finset
open scoped Classical
open private cls sz from Conformability.SeparatorSwap

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}

private theorem neighbor_mass (c : G.Coloring (Fin (D+1))) (i : Fin (D+1))
    (cap : ∀ v, G.degree v ≤ D) :
    (∑ v, (classNeighbors c v i).card) ≤ (cls c i).card*D := by
  classical
  have row (v : V) : (classNeighbors c v i).card =
      ∑ x ∈ cls c i, (if G.Adj x v then 1 else 0) := by
    rw [← card_filter]
    apply congrArg Finset.card
    ext x
    simp only [cls,classNeighbors,mem_filter,mem_univ,true_and,G.mem_neighborFinset]
    exact ⟨fun h => ⟨h.2,h.1.symm⟩,fun h => ⟨h.2.symm,h.1⟩⟩
  simp_rw [row]
  rw [sum_comm]
  calc
    _ ≤ ∑ _ ∈ cls c i, D := by
      apply sum_le_sum
      intro x _
      rw [← card_filter]
      have eq : univ.filter (G.Adj x) = G.neighborFinset x := by ext v;simp
      rw [eq,card_neighborFinset_eq_degree]
      exact cap x
    _ = _ := by simp

/-- If all free classes meet the first shore then a free singleton there
allows too many edges into the large class. The second shore has order
at least n/h, the number of free labels is at least D−g, and the first
shore has order at most D+g. -/
theorem not_all_free_classes_meet_shore {Y F : Finset V} (c : G.Coloring (Fin (D+1)))
    (hc : ExtremalSaturated Y c) (sub : F ⊆ Y)
    (support : ∀ l, sz c l % 2 = 0 → ∃ y ∈ F, c y ≠ l)
    (i : Fin (D+1)) (A B S : Finset V) (L : Finset (Fin (D+1)))
    (dis : Disjoint A B) (cover : A ∪ B = (cls c i ∪ S)ᶜ)
    (anti : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b)
    (free : ∀ l ∈ L, l ≠ i ∧ ∀ v, c v=l → v ∈ A ∪ B ∧ v ∉ F)
    (x : V) (xA : x ∈ A) (cx : c x ∈ L) (sx : sz c (c x)=1)
    (h g : ℕ) (large : 5 ≤ sz c i) (full : D ≤ L.card+g) (aSize : A.card ≤ D+g)
    (bSize : Fintype.card V ≤ h*B.card)
    (force : h*(3*g+2)+g+S.card < sz c i)
    (cap : ∀ v, G.degree v ≤ D)
    (rangeD : Fintype.card V+1 ≤ 2*D) (room : D+1+deficiency G D ≤ Fintype.card V) :
    ∃ l ∈ L, ∀ v ∈ A, c v ≠ l := by
  classical
  by_contra! hmeet
  let I := cls c i
  let n := Fintype.card V
  let f (l : Fin (D+1)) := A.filter (fun v => c v=l)
  let P := L.filter (fun l => (f l).card=1)
  let Q := A.filter (fun v => c v ∈ P)
  have fpos (l) (hl : l ∈ L) : 0 < (f l).card := by
    obtain ⟨v,hv,eq⟩ := hmeet l hl
    exact card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,eq⟩⟩
  have fsum : (∑ l ∈ L, (f l).card) ≤ A.card := by
    rw [show (∑ l ∈ L, (f l).card) = (A.filter (fun v => c v ∈ L)).card from
      sum_card_fiberwise_eq_card_filter A L c]
    exact card_le_card (filter_subset _ _)
  have lm : L.card ≤ A.card := by
    apply le_trans _ fsum
    simpa using sum_le_sum (s := L) (fun l hl => (show 1 ≤ (f l).card from fpos l hl))
  have qp : Q.card = P.card := by
    rw [show Q.card = ∑ l ∈ P, (f l).card from (sum_card_fiberwise_eq_card_filter A P c).symm]
    simpa using sum_const_nat (s := P) (f := fun l => (f l).card) (m := 1)
      (fun l hl => (mem_filter.mp hl).2)
  have lowerQ : 2*L.card ≤ A.card+Q.card := by
    have low (l) (hl : l ∈ L) :
        2 ≤ (f l).card+(if (f l).card=1 then 1 else 0) := by
      have := fpos l hl
      split_ifs <;> omega
    have z := sum_le_sum low
    simp only [sum_const,Nat.nsmul_eq_mul,sum_add_distrib,← card_filter] at z
    change L.card*2 ≤ _+P.card at z
    omega
  have uq (v : V) (hv : v ∈ Q) : I.card ≤ (classNeighbors c v i).card+1 := by
    obtain ⟨vA,vc⟩ := mem_filter.mp hv
    obtain ⟨cl,h₁⟩ := mem_filter.mp vc
    by_cases vx : v=x
    · subst v;exact singleton_source_neighbors c hc x large sx
    have place (w : V) (cw : c w = c v) (wv : w ≠ v) : ¬ G.Adj x w := by
      obtain ⟨wAB,_⟩ := (free _ cl).2 w cw
      have wn : w ∉ A := by
        intro wa
        have vmem : v ∈ f (c v) := mem_filter.mpr ⟨vA,rfl⟩
        have wmem : w ∈ f (c v) := mem_filter.mpr ⟨wa,cw⟩
        exact wv ((card_le_one.mp h₁.le) w wmem v vmem)
      exact anti x xA w ((mem_union.mp wAB).resolve_left wn)
    exact promoted_source_neighbors c hc sub support large vx ((free _ cl).2 v rfl).2
      ((free _ cx).2 x rfl).2 (free _ cl).1 (free _ cx).1 sx place
  have AIB : A.card+B.card+I.card ≤ n := by
    rw [← card_union_of_disjoint dis]
    have no : Disjoint (A ∪ B) I := Finset.disjoint_left.mpr fun w ab wi =>
      (mem_compl.mp (cover ▸ ab)) (mem_union_left _ wi)
    rw [← card_union_of_disjoint no]
    exact card_le_univ _
  have extB (v : V) (hv : v ∈ B) :
      I.card ≤ (classNeighbors c v i).card+(D-G.degree v)+g+S.card := by
    let N := classNeighbors c v i
    have subN : G.neighborFinset v ⊆ (B.erase v ∪ S) ∪ N := by
      intro w hw
      have edge := (G.mem_neighborFinset _ _).mp hw
      by_cases wi : c w=i
      · exact mem_union_right _ (mem_filter.mpr ⟨hw,wi⟩)
      by_cases ws : w ∈ S
      · exact mem_union_left _ (mem_union_right _ ws)
      have wab : w ∈ A ∪ B := by rw [cover];simp [cls,wi,ws]
      have wa : w ∉ A := fun ha => anti w ha v hv edge.symm
      exact mem_union_left _ (mem_union_left _ (mem_erase.mpr
        ⟨edge.ne.symm,(mem_union.mp wab).resolve_left wa⟩))
    have deg := card_le_card subN
    rw [card_neighborFinset_eq_degree] at deg
    have r := card_erase_add_one hv
    have t := card_union_le (B.erase v) S
    have t' := card_union_le (B.erase v ∪ S) N
    have dv := cap v
    change n+1 ≤ 2*D at rangeD
    change I.card ≤ N.card+_+g+S.card
    omega
  let e (v : V) := (classNeighbors c v i).card
  have eqQ : Q.card*(I.card-1) ≤ ∑ v ∈ Q, e v := by
    simpa using sum_le_sum (s := Q) (fun v hv => (show I.card-1 ≤ e v by
      dsimp [e];have := uq v hv;omega))
  have eqB : B.card*(I.card-(g+S.card)) ≤ (∑ v ∈ B, e v)+(∑ v ∈ B, (D-G.degree v)) := by
    rw [← sum_add_distrib]
    simpa using sum_le_sum (s := B) (fun v hv => (show I.card-(g+S.card) ≤ e v+(D-G.degree v) by
      dsimp [e];have := extB v hv;omega))
  have eb : (∑ v ∈ Q, e v)+(∑ v ∈ B, e v) ≤ I.card*D := by
    rw [← sum_union (dis.mono_left (filter_subset _ _))]
    exact (sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _).trans (neighbor_mass c i cap)
  have db : (∑ v ∈ B, (D-G.degree v)) ≤ deficiency G D :=
    sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have dsmall : D ≤ Q.card+3*g := by omega
  have tpos : I.card-1+1 = I.card := by change 5≤I.card at large;omega
  have ti : I.card ≤ n := card_le_univ _
  change D+1+deficiency G D ≤ n at room
  have first := Nat.mul_le_mul_right (I.card-1) dsmall
  have ts := Nat.mul_le_mul_left (3*g) (show I.card-1 ≤ n by omega)
  have maxB : B.card*(I.card-(g+S.card)) ≤ (3*g+2)*n := by
    nlinarith
  have bpos : 0 < B.card := by by_contra! em;rw [show B.card=0 by omega,mul_zero] at bSize;omega
  have bound : I.card-(g+S.card) ≤ h*(3*g+2) := by
    apply Nat.le_of_mul_le_mul_left _ bpos
    calc
      _ ≤ (3*g+2)*n := maxB
      _ ≤ (3*g+2)*(h*B.card) := Nat.mul_le_mul_left _ bSize
      _ = _ := by ac_rfl
  change _ < I.card at force
  omega
end Conformability
