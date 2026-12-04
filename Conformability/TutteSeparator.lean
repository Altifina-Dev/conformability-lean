import Conformability.SeparatorEstimate
namespace Conformability
open SimpleGraph Finset
open scoped Classical
open private cls sz aug from Conformability.SeparatorSwap

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}

noncomputable def separatorVertices (W : Finset V) (X : Set {v : V // v ∉ W}) : Finset V :=
  X.toFinset.image Subtype.val

omit [DecidableRel G.Adj] in
theorem tutte_component_representatives (W : Finset V) (E : Set (Sym2 V))
    (X : Set {v : V // v ∉ W}) :
    (separatorVertices W X).card = X.ncard ∧
    ∃ R : Finset V, DistinctRepresentatives G (W ∪ separatorVertices W X) E R ∧
      R.card = ((⊤ : (requestGraph G W E).Subgraph).deleteVerts X).coe.oddComponents.ncard := by
  classical
  let T := separatorVertices W X
  have tsize : T.card = X.ncard := by
    change (X.toFinset.image Subtype.val).card = _
    rw [card_image_of_injective _ Subtype.val_injective,Set.toFinset_card,
      ← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
  refine ⟨tsize,?_⟩
  let P := requestGraph G W E
  let K := ((⊤ : P.Subgraph).deleteVerts X)
  have memT (v : {v : V // v ∉ W}) : v.val ∈ T ↔ v ∈ X := by
    constructor
    · rintro h
      obtain ⟨w,hw,eq⟩ := mem_image.mp h
      exact Subtype.val_injective eq ▸ Set.mem_toFinset.mp hw
    · intro h
      exact mem_image.mpr ⟨v,Set.mem_toFinset.mpr h,rfl⟩
  have keep (v : {v : V // v ∉ W}) : v ∈ K.verts ↔ v ∉ X := by
    simp [K]
  let Z := W ∪ T
  let lift (v : K.verts) : V := v.val.val
  have extLift : Function.Injective lift := fun _ _ h => Subtype.ext (Subtype.ext h)
  have outside (v : K.verts) : lift v ∉ Z := by
    intro h
    rcases mem_union.mp h with hw|ht
    · exact v.val.property hw
    · exact (keep v.val).mp v.property ((memT v.val).mp ht)
  let forget (w : {v : V // v ∉ Z}) : {v : V // v ∉ W} :=
    ⟨w.val,fun hw => w.property (mem_union_left _ hw)⟩
  have stays (w : {v : V // v ∉ Z}) : forget w ∈ K.verts := by
    apply (keep _).mpr
    exact fun h => w.property (mem_union_right _ ((memT _).mpr h))
  let f : requestGraph G Z E →g K.coe :=
    ⟨fun w => ⟨forget w,stays w⟩,fun {a b} edge => Subgraph.deleteVerts_adj.mpr
      ⟨Set.mem_univ _,(keep _).mp (stays a),Set.mem_univ _,(keep _).mp (stays b),edge⟩⟩
  have invert (v : K.verts) (hv : lift v ∉ Z) : f ⟨lift v,hv⟩ = v := extLift rfl
  let A : Set K.verts := Quot.out '' K.coe.oddComponents
  have represents := ConnectedComponent.Represents.image_out K.coe.oddComponents
  let R := A.toFinset.image lift
  refine ⟨R,⟨?_,?_⟩,?_⟩
  · intro r hr
    obtain ⟨v,_,rfl⟩ := mem_image.mp hr
    exact outside v
  · intro r hr s hs ne
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hr
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hs
    apply Finset.disjoint_left.mpr
    intro w wa wb
    obtain ⟨ar,wr,pat⟩ := (mem_filter.mp wa).2
    obtain ⟨br,_,pbt⟩ := (mem_filter.mp wb).2
    have path := (pat.trans pbt.symm).map f
    rw [invert a ar,invert b br] at path
    have eq := represents.injOn (Set.mem_toFinset.mp ha) (Set.mem_toFinset.mp hb)
      (ConnectedComponent.sound path)
    exact ne (congrArg lift eq)
  · change (A.toFinset.image lift).card = _
    rw [card_image_of_injective _ extLift,Set.toFinset_card,
      ← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact represents.ncard_eq

/-- Under the large-order margins in the separator argument, failure to
match a color yields an actual Tutte separator of bounded cardinality.
Both the number of odd components and the bound on the separator are
statements about the same set. -/
theorem failing_class_bounded_tutte_separator {Y : Finset V} (c : G.Coloring (Fin (D+1)))
    (hc : ExtremalSaturated Y c) {O : V → Finset (Fin (D+1))} (hO : LegalOmissions c O)
    (i : Fin (D+1)) (E : Set (Sym2 V)) (d : ℕ)
    (used : ∀ w, (univ.filter (fun r => s(w,r) ∈ E)).card ≤ d)
    (odd : Odd (Fintype.card V)) (degree : ∀ x, G.degree x ≤ D)
    (order : Fintype.card V+1 ≤ 2*D) (room : D+1+deficiency G D ≤ Fintype.card V)
    (large : 7 ≤ sz c i) (margin : 8*d+40 ≤ (augmentedClass c O i).card)
    (gap : 4*Fintype.card V/(augmentedClass c O i).card+3 < sz c i)
    (fails : ∀ M : (requestGraph G (augmentedClass c O i) E).Subgraph, ¬M.IsPerfectMatching) :
    ∃ X : Set {v : V // v ∉ augmentedClass c O i},
      X.ncard + 2 ≤ ((⊤ : (requestGraph G (augmentedClass c O i) E).Subgraph).deleteVerts X).coe.oddComponents.ncard ∧
      X.ncard ≤ 96*Fintype.card V/(augmentedClass c O i).card +
        (4*Fintype.card V/(augmentedClass c O i).card)*(1+d) + d + 4 := by
  let W := augmentedClass c O i
  have wo := (augmented_class_budget c hc.1 hO 0 ∅ (by simp)).1 i
  have ev : Even (Fintype.card V - W.card) := by
    change Odd W.card at wo
    rw [Nat.odd_iff] at wo odd
    rw [Nat.even_iff]
    omega
  obtain ⟨X,more,bar⟩ := requestGraph_tutte_barrier G W E ev fails
  obtain ⟨size,R,rep,rc⟩ := tutte_component_representatives (G := G) W E X
  refine ⟨X,more,?_⟩
  rw [← size]
  apply separator_bound_with_representatives c hc hO i (separatorVertices W X) R E d used rep
  · rwa [size,rc]
  · rwa [size]
  · exact degree
  · exact order
  · exact room
  · exact large
  · exact margin
  · exact gap
end Conformability
