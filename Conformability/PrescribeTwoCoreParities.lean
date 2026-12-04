import Conformability.OrdinaryShoreParityGroups

namespace Conformability
open SimpleGraph Finset
open scoped Classical
open private shoreDefParity from Conformability.SmallInnerMove
open private rare_filter_count from Conformability.OrdinaryShoreParityGroups
open private splitDegree from Conformability.OddCorePreparation

private theorem exceptional_counts {D n b e o : ℕ} (size : b=n-(D+1)+(D+1-n)) (big : 2≤D)
    (card : o=min e (D+1-b)) (main : min (D+1-b) (D-2)<e)
    (parity : e%2=(D+1-b)%2) (short : ¬D+1-b≤e) :
    n=D+1 ∧ e=D-1 ∧ o=e := by omega

set_option maxHeartbeats 1300000 in
/-- Color the physical boundary and choose all prescribed pairs, empty
classes and singletons on the inner shore in Section 4.3. This includes
the exceptional pair at even order Δ+1 and boundary size Δ−1. -/
theorem prescribe_two_core_parities {S X : Type*} [Fintype S] [Fintype X] (G : SimpleGraph (S⊕X))
    [DecidableRel G.Adj] (D : ℕ) (A : Finset S) (B : Finset X) (Z : Finset S)
    (cap : ∀ v, G.degree v≤D)
    (tiny : 100*(shoreImbalance D (Fintype.card S)+A.card+B.card+3)≤D)
    (budget : 100*deficiency (shoreGraph G) D≤(D/2)*D)
    (inner : ∀ v, 2*(D-(shoreGraph G).degree v)≤D) (outer : ∀ x, 2*(crossingAtOuter G x).card≤D)
    (high : ∀ v∈Z, (shoreGraph G).degree v+Z.card≤D)
    (edge : ∀ u∈A, ∀ v∈A, (shoreGraph G).Adj u v →
      (D-(shoreGraph G).degree u)+(D-(shoreGraph G).degree v)<D)
    (oddCase : Fintype.card S%2=1 →
      shoreParityCount D (Fintype.card S)<deficiency (shoreGraph G) D ∧
      (∀ v, 2*(D-(shoreGraph G).degree v)≤deficiency (shoreGraph G) D+shoreParityCount D (Fintype.card S)) ∧
      (∀ x, 2*(crossingAtOuter G x).card≤deficiency (shoreGraph G) D+shoreParityCount D (Fintype.card S)))
    (evenCase : Fintype.card S%2=0 →
      min (shoreParityCount D (Fintype.card S)) (D-2)<deficiency (shoreGraph G) D) :
    ∃ (O P E : Finset (Fin (D+1))) (p : PhysicalBoundaryData G D A B O (4+4*deficiency (shoreGraph G) D/D)),
      P.card+E.card≤shoreImbalance D (Fintype.card S)+2 ∧
      Nonempty (PrescribedShoreGroups (shoreGraph G) Z P E (fun v => p.ban (.inl v))) ∧
      ∀ i, ((if i∈P then 2 else if i∈E then 0 else 1)+(requestClass p.boundary i).card)%2=Fintype.card S%2 := by
  classical
  let J := shoreGraph G
  let n := Fintype.card S
  let e := deficiency J D
  let b := shoreImbalance D n
  let target := shoreParityCount D n
  have size : b=n-(D+1)+(D+1-n) := rfl
  change 100*(b+A.card+B.card+3)≤D at tiny
  have nroom : n≤2*(D+1) := by omega
  have capJ (v : S) : J.degree v≤D := by
    have := splitDegree G v;have := cap (.inl v);change (shoreGraph G).degree v≤D;omega
  let non : Nonempty S := Fintype.card_pos_iff.mp (by change 0<n;omega)
  have parity : e%2=target%2 := shoreDefParity J D capJ nroom
  have parOdd (h : n%2=1) : target=b := by change (if n%2=1 then b else D+1-b)=b;rw [ite_eq_left h]
  have parEven (h : n%2=0) : target=D+1-b := by change (if n%2=1 then b else D+1-b)=D+1-b;rw [ite_eq_right (by omega)]
  have targetMax : target≤D+1 := by by_cases o : n%2=1 <;> [rw [parOdd o];rw [parEven (by omega)]] <;> omega
  obtain ⟨O,_,cardO⟩ := exists_subset_card_eq (s:=(univ : Finset (Fin (D+1)))) (n:=min e target)
    (by rw [card_univ,Fintype.card_fin];exact (min_le_right ..).trans targetMax)
  have pmax : O.card≤e := cardO.trans_le (min_le_left ..)
  have same : O.card%2=e%2 := by rw [cardO];by_cases h : e≤target <;> simp [min_def,h,parity]
  let PData := PhysicalBoundaryData G D A B O (4+4*e/D)
  have ordinary (p : PData) (W : Finset (Fin (D+1))) (sz : W.card=b)
      (names : ∀ i, i∈W ↔ (if n%2=1 then i∈O else i∉O))
      (free : D+1<n → ∀ i∈W, (p.innerSupport i).card≤min W.card 2) :
      ∃ (P E : Finset (Fin (D+1))) (z : PData), P.card+E.card≤b+2 ∧
        Nonempty (PrescribedShoreGroups J Z P E (fun v => z.ban (.inl v))) ∧
        ∀ i, ((if i∈P then 2 else if i∈E then 0 else 1)+(requestClass z.boundary i).card)%2=n%2 := by
    obtain ⟨P,E,union,count,groups⟩ := ordinary_shore_parity_groups J D Z W _ sz (by omega) capJ high inner free
    exact ⟨P,E,p,by omega,groups,physical_shore_group_parity p P E n (fun i => union ▸ names i)⟩
  refine ⟨O,?_⟩
  by_cases odd : n%2=1
  · obtain ⟨en,left,right⟩ := oddCase odd
    change target<e at en
    have card : O.card=b := cardO.trans ((min_eq_right en.le).trans (parOdd odd))
    have equal : O.card=target := cardO.trans (min_eq_right en.le)
    obtain ⟨p,rare⟩ := physical_rare_odd G D A B O cap (by change 2≤e+O.card;omega)
      (fun v => le_min (inner v) (by rw [equal];exact left v))
      (fun x => le_min (outer x) (by rw [equal];exact right x)) pmax same (by omega)
    exact ordinary p O card (fun i => by simp [odd]) (fun more i hi => (rare i hi).trans (by omega))
  · have even : n%2=0 := by omega
    have main : min target (D-2)<e := evenCase even
    have cardTiny : 100*(D+1-O.card+A.card+B.card+1)≤D := by rw [parEven even] at cardO main;omega
    have strong : D≤e+O.card := by rw [parEven even] at cardO main;omega
    obtain ⟨p,rare,sole,unused⟩ := physical_rare_even G D A B O cap (by change 2≤e+O.card;omega)
      (fun v => le_min (inner v) ((inner v).trans strong)) (fun x => le_min (outer x) ((outer x).trans strong))
      pmax same cardTiny budget edge
    by_cases normal : target≤e
    · have card : Oᶜ.card=b := by rw [card_compl,Fintype.card_fin,cardO,min_eq_right normal,parEven even];omega
      apply ordinary p Oᶜ card (fun i => by simp [odd])
      intro more i hi
      have off := mem_compl.mp hi
      by_cases one : b=1
      · have d : O.card=D := by rw [cardO,min_eq_right normal,parEven even,one];omega
        rw [sole d i off];omega
      · have bound := rare i off;omega
    · have exception : n=D+1 ∧ e=D-1 ∧ O.card=e := by
        apply exceptional_counts size (by omega) (cardO.trans (congrArg (min e) (parEven even)))
        · simpa only [parEven even] using main
        · simpa only [parEven even] using parity
        · simpa only [parEven even] using normal
      obtain ⟨eqn,eqe,oe⟩ := exception
      have noZero : ∃ v, J.degree v<D := by
        by_contra! h
        have zero : e=0 := sum_eq_zero (fun v _ => Nat.sub_eq_zero_of_le (h v))
        omega
      obtain ⟨i,off,blank⟩ := unused oe (by omega)
      have inRare := mem_compl.mpr off
      let P : Finset (Fin (D+1)) := {i}
      let E := Oᶜ.erase i
      have pc : P.card=1 := card_singleton _
      have ec : E.card=1 := by
        dsimp [E];rw [card_erase_of_mem inRare,card_compl,Fintype.card_fin];omega
      have dis : Disjoint P E := Finset.disjoint_left.mpr fun _ hp he => (mem_erase.mp he).1 (mem_singleton.mp hp)
      have matchable := exceptional_shore_pair J Z D eqn noZero high
      have groups := prescribed_shore_groups J Z P E (fun v => p.ban (.inl v)) dis 1 matchable
        (fun j hj => by
          have eq : j=i := mem_singleton.mp hj
          rw [eq,pc]
          exact (Nat.add_le_add_left ((rare_filter_count _ _ _ _).trans blank).le 1).trans (by decide))
        (by rw [Fintype.card_fin,pc,ec];change n+1=D+1+1;omega)
      have which (j : Fin (D+1)) : j∈P∪E ↔ (if n%2=1 then j∈O else j∉O) := by
        simp only [P,E,mem_union,mem_singleton,mem_erase,mem_compl,ite_eq_right odd]
        by_cases eq : j=i
        · subst j;tauto
        · tauto
      exact ⟨P,E,p,by change P.card+E.card≤b+2;omega,groups,physical_shore_group_parity p P E n which⟩

end Conformability
