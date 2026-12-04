import Conformability.ResidualStarPalettes
import Conformability.Exchange

namespace Conformability.CrossingSelection
open SimpleGraph Finset
open scoped Classical
open private previous_color_at_leaves from Conformability.MultiStarColoring

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}

noncomputable def omissionPalette (c : G.Coloring (Fin (D+1))) (O : V → Finset (Fin (D+1))) (v : V) :=
  (insert (c v) (O v))ᶜ

omit [DecidableRel G.Adj] in
private theorem request_iff (c : G.Coloring (Fin (D+1))) (O : V → Finset (Fin (D+1)))
    (v : V) (l : Fin (D+1)) : l∈omissionPalette c O v ↔ v∉augmentedClass c O l := by
  classical
  change l∈(insert (c v) (O v))ᶜ ↔ v∉(univ.filter (fun w => c w=l) ∪ univ.filter (fun w => l∈O w))
  simp [eq_comm]

/-- At every smaller order the prescribed boundary omissions already work.
At the endpoint the private omissions can be reassigned. -/
theorem prepare_marked_stars {Y : Finset V} (c : G.Coloring (Fin (D+1))) (hc : ExtremalSaturated Y c)
    {O : V → Finset (Fin (D+1))} (hO : LegalOmissions c O) (U₀ : Finset V)
    (large : 6≤D) (cap : ∀ v, G.degree v≤D) (order : Fintype.card V+1≤2*D)
    (room : D+1+deficiency G D≤Fintype.card V)
    (hY : ∀ y∈Y, G.degree y<D) (hYs : 2≤Y.card ∨ ∀ y, G.degree y<D → y∈Y)
    (classes : ∀ l, colorClassSize (fun v => c v) l+1≤(D+1)/8)
    (heavy : ∀ v, (D+1)/8<D-G.degree v → v∈U₀) (few : 12*U₀.card+16≤D+1) :
    ∃ (O' : V → Finset (Fin (D+1))), LegalOmissions c O' ∧
      (Fintype.card V+1<2*D → O'=O) ∧ Nonempty (ListEdgeColoring (touchingCenters G U₀) (omissionPalette c O')) := by
  classical
  have chooseO : ∃ (Q : V → Finset (Fin (D+1))), LegalOmissions c Q ∧
      (Fintype.card V+1<2*D → Q=O) ∧
      ∀ x i, x∉augmentedClass c Q i → ∃ z, G.Adj x z ∧ z∉augmentedClass c Q i := by
    by_cases small : Fintype.card V+1<2*D
    · refine ⟨O,hO,fun _ => rfl,?_⟩
      intro x i hx
      by_contra! h
      have sub : G.neighborFinset x⊆augmentedClass c O i := fun z hz => h z ((G.mem_neighborFinset x z).mp hz)
      exact small.ne (stranded_request_classification c hc hO cap order room hY hYs hx sub).1
    · obtain ⟨Q,hQ,h⟩ := omissions_with_neighbor_requests c hc hO large cap order room hY hYs
      exact ⟨Q,hQ,fun f => (small f).elim,h⟩
  obtain ⟨Q,hQ,keep,requests⟩ := chooseO
  have size (v : V) : (omissionPalette c Q v).card=G.degree v := by
    simp only [omissionPalette,card_compl,Fintype.card_fin,card_insert_of_notMem (hQ.avoids v),hQ.row]
    have := cap v;omega
  have col (i : Fin (D+1)) : (univ.filter (fun v => i∉omissionPalette c Q v)).card≤(D+1)/8 := by
    have eq : univ.filter (fun v => i∉omissionPalette c Q v)=augmentedClass c Q i := by
      ext v;simp [request_iff]
    rw [eq]
    have sum := card_union_le (univ.filter (fun v => c v=i)) (univ.filter (fun v => i∈Q v))
    rw [hQ.column] at sum
    have e : evenClassIndicator (colorClassSize (fun v => c v) i) ≤ 1 := Nat.sub_le 1 _
    change (augmentedClass c Q i).card≤colorClassSize (fun v => c v) i+evenClassIndicator (colorClassSize (fun v => c v) i) at sum
    exact sum.trans ((Nat.add_le_add_left e _).trans (classes i))
  refine ⟨Q,hQ,keep,color_edges_touching_centers (b:=fun v => D-G.degree v) ?_⟩
  refine ⟨fun v => ?_,?_,?_,?_,?_,?_,?_⟩
  · rw [size];exact le_of_eq (by congr 1;exact Subsingleton.elim _ _)
  · intro v;rw [Fintype.card_fin,size];have := cap v;omega
  · change deficiency G D+3≤Fintype.card (Fin (D+1));rw [Fintype.card_fin];omega
  · intro l;rw [Fintype.card_fin]
    exact (congrArg Finset.card (filter_congr_decidable _ _ _)).le.trans (col l)
  · simpa only [Fintype.card_fin] using heavy
  · simpa only [Fintype.card_fin] using few
  · intro x _ _ l hl
    obtain ⟨w,adj,q⟩ := requests x l ((request_iff ..).mp hl)
    exact ⟨w,adj,(request_iff ..).mpr q⟩

/-- After coloring the high stars, at most one original omission and one
leaf per star forbid a label outside its own vertex class. -/
theorem marked_star_exclusions (c : G.Coloring (Fin (D+1))) {O : V → Finset (Fin (D+1))}
    (hO : LegalOmissions c O) (U₀ : Finset V)
    (p : ListEdgeColoring (touchingCenters G U₀) (omissionPalette c O))
    (h : ℕ) (low : ∀ v∉U₀, D-G.degree v≤h) :
    ∃ X : Fin (D+1) → Finset V, (∀ l, (X l).card≤1+U₀.card) ∧
      (∀ v∉U₀, ∀ l∉p.free v, c v=l ∨ v∈X l) ∧
      ∀ v∉U₀, (p.free v)ᶜ.card≤1+h+U₀.card := by
  classical
  let N := U₀ᶜ
  let leaves (i : Fin (D+1)) := univ.filter (fun w : N => i∈p.used w.val)
  let extra (i : Fin (D+1)) := univ.filter (fun w => i∈O w)
  let X (i : Fin (D+1)) := extra i ∪ (leaves i).map (Function.Embedding.subtype (·∈N))
  have align (i : Fin (D+1)) (d e : DecidablePred (fun w : N => i∈p.used w.val)) :
      (@filter _ (fun w : N => i∈p.used w.val) d univ).card=(@filter _ (fun w : N => i∈p.used w.val) e univ).card := by
    rw [Subsingleton.elim d e]
  have leafbound (i : Fin (D+1)) : (leaves i).card≤U₀.card :=
    (align i _ _).le.trans (previous_color_at_leaves p U₀ N (fun w hw z hz => ((touchingCenters G U₀).mem_neighborFinset w z).mp hz |>.2.resolve_left (mem_compl.mp hw)) i)
  have e (i : Fin (D+1)) : (extra i).card≤1 := (hO.column i).le.trans (Nat.sub_le 1 _)
  refine ⟨X,fun l => (card_union_le ..).trans (Nat.add_le_add (e l) (by rw [card_map];exact leafbound l)),?_,?_⟩
  · intro v hv l hl
    by_cases inClass : c v=l
    · exact .inl inClass
    right
    by_cases omitted : l∈O v
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,omitted⟩)
    have allowed : l∈omissionPalette c O v := mem_compl.mpr (fun bad => (mem_insert.mp bad).elim (fun eq => inClass eq.symm) omitted)
    simp only [ListEdgeColoring.free,mem_sdiff] at hl
    have used : l∈p.used v := by_contra (fun bad => hl ⟨allowed,bad⟩)
    let x : N := ⟨v,mem_compl.mpr hv⟩
    exact mem_union_right _ (mem_map.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,used⟩,rfl⟩)
  · intro v hv
    have row := (residual_star_omissions p).1 ⟨v,mem_compl.mpr hv⟩
    rw [card_compl]
    apply row.trans
    have eq : Fintype.card (Fin (D+1))-(omissionPalette c O v).card=(insert (c v) (O v)).card := by
      rw [←card_compl];simp [omissionPalette]
    rw [eq,card_insert_of_notMem (hO.avoids v),hO.row]
    have := low v hv;omega
end Conformability.CrossingSelection
