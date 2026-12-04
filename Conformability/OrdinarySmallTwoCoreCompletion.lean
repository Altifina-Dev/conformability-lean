import Conformability.SmallResidualCoreCompletion
import Conformability.TwoCorePreparedGeometry

namespace Conformability.CrossingSelection
open SimpleGraph Finset
open scoped Classical

/-- Complete the whole residual in Cases (1) and (2) of Section 4.1.
The prescribed lists and the vertex coloring are those returned by the
exterior preparation, with its high stars already colored. -/
theorem ordinary_small_two_core_completion :
    ∃ k : ℕ, 10000≤k ∧ ∃ N : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      {D : ℕ}, N≤D → (∀ v, G.degree v≤D) → Fintype.card V+1≤2*D → deficiency G D<D →
      ∀ (A B U Z : Finset V) (a : ℕ), Disjoint A B → Disjoint A U → Disjoint B U → A∪B∪U=univ →
      Z⊆U → U.card≤a → Z.card≤k → 100*a≤D/(k*k) → D≤A.card+a → D≤B.card+a →
      (∀ v∈A, D≤(G.neighborFinset v∩A).card+a) → (∀ v∈B, D≤(G.neighborFinset v∩B).card+a) →
      (∀ v∉Z, D-G.degree v≤D/k) → (∀ v∈Z, D/(k*k)/2≤D-G.degree v) →
      ∀ (P : ↥Zᶜ → Finset (Fin (D+1))) (c : (afterStars G Z).Coloring (Fin (D+1))),
      (∀ v, c v∉P v) → (∀ v, (P v).card=(afterStars G Z).degree v) →
      (∀ i, Even ((univ.filter (fun v => i∈P v)).card)) → (∀ v, D+1-(P v).card≤1+D/k+Z.card) →
      (∀ i, (univ.filter (fun v => i∉P v)).card≤10+Z.card) → Nonempty (ListEdgeColoring (afterStars G Z) P) := by
  obtain ⟨k,large,N₀,complete⟩ := small_residual_core_completion
  obtain ⟨N₁,paths⟩ := prepared_original_ordinary_paths k large
  refine ⟨k,large,max N₀ N₁,?_⟩
  intro V _ G _ D big cap order budget A B U Z a ab au bu cover zu us zs cut la lb left right low high P c avoids rows even miss col
  classical
  let L (v : V) := if h : v∈Zᶜ then P ⟨v,h⟩ else ∅
  have preserve (v : ↥Zᶜ) : L v.val=P v := by simp only [L,dite_eq_left v.property]
  have rc (v) (vz : v∉Z) : (L v)ᶜ.card≤1+D/k+Z.card := by
    let x : ↥Zᶜ := ⟨v,mem_compl.mpr vz⟩
    change (L x.val)ᶜ.card≤_
    rw [preserve,card_compl,Fintype.card_fin];exact miss x
  have cg (i) : (univ.filter (fun v => v∉Z ∧ i∉L v)).card≤10+Z.card := by
    let O := univ.filter (fun v : ↥Zᶜ => i∉P v)
    have sub : univ.filter (fun v => v∉Z ∧ i∉L v)⊆O.map (Function.Embedding.subtype (·∈Zᶜ)) := by
      intro v hv
      obtain ⟨vz,vi⟩ := (mem_filter.mp hv).2
      let x : ↥Zᶜ := ⟨v,mem_compl.mpr vz⟩
      exact mem_map.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,fun hi => vi (preserve x ▸ hi)⟩,rfl⟩
    exact (card_le_card sub).trans ((card_map _).le.trans (col i))
  obtain ⟨A',B',T,aa,bb,tu,ab',az,bz,part,zt,extA,extB,R,load⟩ :=
    paths ((le_max_right ..).trans big) cap order budget A B U Z a ab au bu cover zu us zs cut la lb left right low high L rc cg
  have size := card_le_univ (A'∪B')
  rw [card_union_of_disjoint ab'] at size
  have a' := card_le_card aa
  have b' := card_le_card bb
  have lists := complete G ((le_max_left ..).trans big) A' B' Z T a cut ab' az bz zt part ((card_le_card tu).trans us)
    (by omega) (by omega) (by omega) (by omega) (fun v hv => by have := low v hv;omega)
    extA extB L c (fun v i hi eq => avoids v (eq ▸ preserve v ▸ hi))
    (fun v => (congrArg Finset.card (preserve v)).trans (rows v))
    (fun i => by simpa only [preserve] using even i)
    (fun v hv => (rc v hv).trans (by omega)) (fun i => by
      simp only [preserve];exact (col i).trans (by omega)) R load
  simpa only [preserve] using lists
end Conformability.CrossingSelection
