import Conformability.SmallCutFirstFamily
import Conformability.PhysicalShoreDegrees
import Conformability.ForbiddenLabels

/-! Distinct second-family colors on internal and omission edges of the smaller shore. -/

namespace Conformability.BipartiteAuxiliary

open Finset SimpleGraph
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable abbrev smallSideEdges (A : Finset V) (D : ℕ) :=
  Aᶜ.biUnion (fun v => (graph G A ∅ D).incidenceFinset (.inl v))

noncomputable abbrev smallSideTokens (A : Finset V) (D : ℕ) :=
  (v : (Aᶜ : Finset V)) × (graph G A ∅ D).incidenceFinset (Sum.inl v.val)

noncomputable def tokenEdge (A : Finset V) (D : ℕ) (u : smallSideTokens G A D) : smallSideEdges G A D :=
  ⟨u.2.val,mem_biUnion.mpr ⟨u.1.val,u.1.property,u.2.property⟩⟩

theorem small_token_count (A : Finset V) (D m : ℕ) (cap : ∀ u,G.degree u ≤ D)
    (size : A.card=D) (missing : edgeCutSize G A+m=A.card*Aᶜ.card) :
    Fintype.card (smallSideTokens G A D)=m := by
  have cross (u : V) : crossNeighbors G Aᶜ u=crossNeighbors G A u := by ext v; simp [crossNeighbors]; tauto
  have total := shore_deficit_sum G Aᶜ D cap
  simp_rw [cross] at total
  rw [edgeCutSize_compl,show Aᶜ.card*D=A.card*Aᶜ.card by rw [size,Nat.mul_comm]] at total
  rw [Fintype.card_sigma]
  simp only [Fintype.card_coe,card_incidenceFinset_eq_degree,zero_center_degree G A D cap]
  rw [sum_coe_sort Aᶜ (fun u => D-(crossNeighbors G A u).card)]
  omega

private theorem token_surj (A : Finset V) (D : ℕ) : Function.Surjective (tokenEdge G A D) := by
  intro e
  obtain ⟨v,hv,he⟩ := mem_biUnion.mp e.property
  exact ⟨⟨⟨v,hv⟩,⟨e.val,he⟩⟩,Subtype.ext rfl⟩

/-- Every chosen second-family index accounts for at most two original
incidences, one at each endpoint of its unique edge. -/
theorem token_class_bound (A : Finset V) (D r : ℕ) (c : smallSideEdges G A D ↪ Fin r) (j : Fin r) :
    (univ.filter (fun u : smallSideTokens G A D => c (tokenEdge G A D u)=j)).card ≤ 2 := by
  let T := univ.filter (fun u : smallSideTokens G A D => c (tokenEdge G A D u)=j)
  change T.card ≤ 2
  by_cases h : T.Nonempty
  · obtain ⟨u,hu⟩ := h
    let e := (tokenEdge G A D u).val
    have same (a : T) : a.val.2.val=e :=
      congrArg Subtype.val (c.injective ((mem_filter.mp a.property).2.trans (mem_filter.mp hu).2.symm))
    let f (a : T) : e.toFinset := ⟨Sum.inl a.val.1.val,by
      apply Sym2.mem_toFinset.mpr
      rw [← same a]
      exact ((graph G A ∅ D).mem_incidenceFinset.mp a.val.2.property).2⟩
    have finj : Function.Injective f := by
      rintro ⟨⟨a,i⟩,ha⟩ ⟨⟨b,k⟩,hb⟩ eq
      have ab : a=b := Subtype.ext (Sum.inl.inj (congrArg Subtype.val eq))
      subst b
      have ik : i=k := Subtype.ext ((same ⟨⟨a,i⟩,ha⟩).trans (same ⟨⟨a,k⟩,hb⟩).symm)
      subst k
      rfl
    have bound := Fintype.card_le_of_injective f finj
    rw [Fintype.card_coe,Fintype.card_coe,Sym2.card_toFinset] at bound
    split at bound <;> omega
  · rw [not_nonempty_iff_eq_empty.mp h,card_empty]
    omega

/-- Construct all second-family edge labels on B and proper vertex labels on A
with multiplicity exactly one plus their number of used original ends on B. -/
theorem small_second_family (A : Finset V) (D m : ℕ) (cap : ∀ u,G.degree u ≤ D)
    (aSize : A.card=D) (bSize : Aᶜ.card+1=D) (missing : edgeCutSize G A+m=A.card*Aᶜ.card)
    (small : 100*(m+1)<D) :
    ∃ (c : smallSideEdges G A D ↪ Fin (D-m)) (col : (onShore G A).Coloring (Fin (D-m))),
      ∀ j, (univ.filter (fun a => col a=j)).card =
        1+(univ.filter (fun u : smallSideTokens G A D => c (tokenEdge G A D u)=j)).card := by
  have count := small_token_count G A D m cap aSize missing
  have limit := Fintype.card_le_of_surjective (tokenEdge G A D) (token_surj G A D)
  let c := (Fintype.equivFin (smallSideEdges G A D)).toEmbedding.trans (Fin.castLEEmb (by omega : _ ≤ D-m))
  let s (j : Fin (D-m)) := (univ.filter (fun u : smallSideTokens G A D => c (tokenEdge G A D u)=j)).card
  have total : ∑ j,s j=m := by
    apply Eq.trans _ count
    simpa [s] using sum_card_fiberwise_eq_card_filter univ univ (fun u => c (tokenEdge G A D u))
  have degrees (v : A) : (onShore G A).degree v ≤ m+1 := by
    have h := shore_degree_deficit G A A D cap (Or.inl (Subset.refl _)) v
    have miss := missing_degree G A v.val
    rw [ite_eq_left v.property] at miss
    have num := missing_edge_count G A
    have z := card_le_card ((missingGraph G A).incidenceFinset_subset v.val)
    rw [card_incidenceFinset_eq_degree] at z
    omega
  have size : (∑ j, (1+s j))=Fintype.card A := by
    rw [sum_add_distrib,total]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.mul_one,Fintype.card_coe]
    change D-m+m=A.card
    omega
  obtain ⟨col,mult,_⟩ := lemma_3_2 (onShore G A) (fun _ => ∅) (fun j => 1+s j) 3 0 0 (m+1)
    size (fun j => by have h := token_class_bound G A D (D-m) c j; change s j ≤ 2 at h; omega)
    (by simp) (by simp) degrees (by rw [Fintype.card_coe]; omega)
  exact ⟨c,col,mult⟩

end Conformability.BipartiteAuxiliary
