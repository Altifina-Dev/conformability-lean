import Conformability.SmallCutSecondFamily

/-! Physical colors already used at each end of an incomplete crossing star. -/

namespace Conformability.BipartiteAuxiliary

open Finset SimpleGraph Overfull Overfull.PaletteBounds
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable def occupiedFirst (A : Finset V) (D r : ℕ)
    (f : (graph G A ∅ D).lineGraph.Coloring (Fin r)) (v : V) : Finset (Fin r) :=
  univ.filter (fun i => Sum.inl v ∈ endpoints f i)

theorem occupiedFirst_size (A : Finset V) (D r : ℕ)
    (f : (graph G A ∅ D).lineGraph.Coloring (Fin r)) (v : V) :
    (occupiedFirst G A D r f v).card=(graph G A ∅ D).degree (.inl v) := by
  let J := graph G A ∅ D
  have eq : occupiedFirst G A D r f v=(missingColors J f (.inl v))ᶜ := by
    ext c
    simp [occupiedFirst,mem_endpoints,J]
  rw [eq,card_compl,Fintype.card_fin,card_missingColors]
  have bound : J.degree (.inl v) ≤ r := by
    simpa only [card_incidenceSet_eq_degree,Fintype.card_fin] using
      Fintype.card_le_of_injective _ (incidentColor_injective J f (.inl v))
  change r-(r-J.degree (.inl v))=J.degree (.inl v)
  omega

theorem occupiedFirst_column (A : Finset V) (D r : ℕ) (f : (graph G A ∅ D).lineGraph.Coloring (Fin r)) (i : Fin r) :
    (univ.filter (fun v : A => i∈occupiedFirst G A D r f v.val)).card =
      (endpoints f i ∩ A.map Function.Embedding.inl).card := by
  let inc : A ↪ Vertex G D := (Function.Embedding.subtype (fun v => v∈A)).trans Function.Embedding.inl
  have eq : (univ.filter (fun v : A => i∈occupiedFirst G A D r f v.val)).map inc =
      endpoints f i ∩ A.map Function.Embedding.inl := by
    ext x
    constructor
    · intro h
      obtain ⟨v,hv,rfl⟩ := mem_map.mp h
      exact mem_inter.mpr ⟨(mem_filter.mp (mem_filter.mp hv).2).2,mem_map.mpr ⟨v.val,v.property,rfl⟩⟩
    · intro h
      obtain ⟨hit,ha⟩ := mem_inter.mp h
      obtain ⟨v,hv,rfl⟩ := mem_map.mp ha
      exact mem_map.mpr ⟨⟨v,hv⟩,mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,hit⟩⟩,rfl⟩
  rw [← eq,card_map]

noncomputable def incidentSecond (A : Finset V) (D s : ℕ) (c : smallSideEdges G A D ↪ Fin s) (v : (Aᶜ : Finset V)) :
    ((graph G A ∅ D).incidenceFinset (.inl v.val) : Type) ↪ Fin s where
  toFun e := c (tokenEdge G A D ⟨v,e⟩)
  inj' _ _ eq := Subtype.ext (congrArg (fun z : smallSideEdges G A D => z.val) (c.injective eq))

noncomputable def occupiedSecond (A : Finset V) (D s : ℕ) (c : smallSideEdges G A D ↪ Fin s) (v : (Aᶜ : Finset V)) :
    Finset (Fin s) := univ.map (incidentSecond G A D s c v)

theorem occupiedSecond_size (A : Finset V) (D s : ℕ) (c : smallSideEdges G A D ↪ Fin s) (v : (Aᶜ : Finset V)) :
    (occupiedSecond G A D s c v).card=(graph G A ∅ D).degree (.inl v.val) := by
  rw [occupiedSecond,card_map,card_univ,Fintype.card_coe,card_incidenceFinset_eq_degree]

theorem occupiedSecond_column (A : Finset V) (D s : ℕ) (c : smallSideEdges G A D ↪ Fin s) (j : Fin s) :
    (univ.filter (fun v : (Aᶜ : Finset V) => j∈occupiedSecond G A D s c v)).card =
      (univ.filter (fun u : smallSideTokens G A D => c (tokenEdge G A D u)=j)).card := by
  let S := univ.filter (fun u : smallSideTokens G A D => c (tokenEdge G A D u)=j)
  let T := univ.filter (fun v : (Aᶜ : Finset V) => j∈occupiedSecond G A D s c v)
  let head (u : S) : T := ⟨u.val.1,mem_filter.mpr ⟨mem_univ _,
    mem_map.mpr ⟨u.val.2,mem_univ _,(mem_filter.mp u.property).2⟩⟩⟩
  have inj : Function.Injective head := by
    rintro ⟨⟨x,e⟩,h⟩ ⟨⟨y,d⟩,p⟩ same
    have xy : x=y := congrArg Subtype.val same
    subst y
    have ee : e=d := (incidentSecond G A D s c x).injective ((mem_filter.mp h).2.trans (mem_filter.mp p).2.symm)
    subst d
    rfl
  have sur : Function.Surjective head := by
    intro x
    obtain ⟨e,_,h⟩ := mem_map.mp (mem_filter.mp x.property).2
    exact ⟨⟨⟨x.val,e⟩,mem_filter.mpr ⟨mem_univ _,h⟩⟩,Subtype.ext rfl⟩
  simpa only [Fintype.card_coe] using (Fintype.card_congr (Equiv.ofBijective head ⟨inj,sur⟩)).symm

noncomputable def starNeighbors (A : Finset V) (v : V) : Finset A := univ.filter (fun u => G.Adj v u.val)

theorem starNeighbors_size (A : Finset V) (v : V) (outside : v∉A) :
    (starNeighbors G A v).card=(crossNeighbors G A v).card := by
  let inc := Function.Embedding.subtype (fun u => u∈A)
  have e : (starNeighbors G A v).map inc=crossNeighbors G A v := by
    ext u
    constructor
    · intro h
      obtain ⟨w,hw,rfl⟩ := mem_map.mp h
      exact mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr (mem_filter.mp hw).2,fun iff => outside (iff.mpr w.property)⟩
    · intro h
      obtain ⟨adj,diff⟩ := mem_filter.mp h
      have hu : u∈A := by by_contra no; exact diff ⟨fun h => (outside h).elim,fun h => (no h).elim⟩
      exact mem_map.mpr ⟨⟨u,hu⟩,mem_filter.mpr ⟨mem_univ _,(G.mem_neighborFinset _ _).mp adj⟩,rfl⟩
  rw [← e,card_map]

end Conformability.BipartiteAuxiliary
