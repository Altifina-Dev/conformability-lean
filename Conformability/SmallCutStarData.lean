import Conformability.SmallCutInitialPalettes
import Conformability.SmallCutStarMatchings

/-! Obtaining the simultaneous matchings on the incomplete physical crossing stars. -/

namespace Conformability.BipartiteAuxiliary

open Finset SimpleGraph Overfull Overfull.PaletteBounds
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable abbrev BadStars (A : Finset V) := imperfectStars G A

def badInB {A : Finset V} (t : BadStars G A) : (Aᶜ : Finset V) := ⟨t.val,(mem_filter.mp t.property).1⟩

structure SmallFamilies (A : Finset V) (D m : ℕ) where
  first : (graph G A ∅ D).lineGraph.Coloring (Fin (m+1))
  second : smallSideEdges G A D ↪ Fin (D-m)
  left : (onShore G A).Coloring (Fin (D-m))
  names : BadStars G A ↪ Fin (m+1)
  firstCounts : ∀ i, 2 ≤ (endpoints first i ∩ A.map Function.Embedding.inl).card ∧
    (endpoints first i ∩ A.map Function.Embedding.inl).card ≤ D/2+3
  secondCounts : ∀ j, (univ.filter (fun a => left a=j)).card=
    1+(univ.filter (fun u : smallSideTokens G A D => second (tokenEdge G A D u)=j)).card

theorem small_families (A : Finset V) (D m : ℕ) (cap : ∀ v,G.degree v ≤ D)
    (aSize : A.card=D) (bSize : Aᶜ.card+1=D) (missing : edgeCutSize G A+m=A.card*Aᶜ.card)
    (pos : 0<m) (small : 100*(m+1)<D) : Nonempty (SmallFamilies G A D m) := by
  obtain ⟨f,first⟩ := small_first_family G A D m cap aSize bSize missing small
  obtain ⟨c,left,second⟩ := small_second_family G A D m cap aSize bSize missing small
  have size := (small_cut_geometry G A D m aSize cap missing).2.1
  let names := (Fintype.equivFin (BadStars G A)).toEmbedding.trans (Fin.castLEEmb
    (by rw [Fintype.card_coe]; exact size.trans (Nat.le_succ m) : _ ≤ m+1))
  exact ⟨⟨f,c,left,names,fun i => ⟨(first i).1,(first i).2 pos⟩,second⟩⟩

variable {G} {A : Finset V} {D m : ℕ}

noncomputable def SmallFamilies.atA (p : SmallFamilies G A D m) (a : A) :=
  (occupiedFirst G A D (m+1) p.first a.val).disjSum {p.left a}

noncomputable def SmallFamilies.available (p : SmallFamilies G A D m) (t : BadStars G A) :
    Finset (Fin (m+1) ⊕ Fin (D-m)) :=
  (({p.names t} : Finset (Fin (m+1))).disjSum (occupiedSecond G A D (D-m) p.second (badInB G t)))ᶜ

theorem SmallFamilies.match (p : SmallFamilies G A D m) (cap : ∀ v,G.degree v ≤ D)
    (aSize : A.card=D) (missing : edgeCutSize G A+m=A.card*Aᶜ.card) (small : 100*(m+1)<D) :
    ∃ assign : ∀ t : BadStars G A,starNeighbors G A t.val ≃ p.available t,
      (∀ t (a : starNeighbors G A t.val),(assign t a).val ∉ p.atA a.val) ∧
      ∀ t v (a : starNeighbors G A t.val) (b : starNeighbors G A v.val),
        t ≠ v → a.val=b.val → (assign t a).val ≠ (assign v b).val := by
  let C := Fin (m+1) ⊕ Fin (D-m)
  have num : Fintype.card C=D+1 := by simp only [C,Fintype.card_sum,Fintype.card_fin]; omega
  have nT := (small_cut_geometry G A D m aSize cap missing).2.1
  change (BadStars G A).card ≤ m at nT
  have info (t : BadStars G A) : (starNeighbors G A t.val).card=(crossNeighbors G A t.val).card ∧
      D-m ≤ (starNeighbors G A t.val).card ∧ (crossNeighbors G A t.val).card ≤ D := by
    have outside : t.val∉A := mem_compl.mp (badInB G t).property
    have eq := starNeighbors_size G A t.val outside
    have de := missing_degree G A t.val
    rw [ite_eq_right outside,aSize] at de
    have edges := missing_edge_count G A
    have bd := card_le_card ((missingGraph G A).incidenceFinset_subset t.val)
    rw [card_incidenceFinset_eq_degree] at bd
    exact ⟨eq,by omega,by omega⟩
  apply match_small_stars (fun t : BadStars G A => starNeighbors G A t.val) p.available p.atA (m+2) (D/2+3)
  · intro t
    have h := info t
    rw [SmallFamilies.available,card_compl,card_disjSum,card_singleton,occupiedSecond_size,zero_center_degree G A D cap]
    change _ = Fintype.card C-(1+(D-(crossNeighbors G A t.val).card))
    omega
  · intro a
    rw [SmallFamilies.atA,card_disjSum,card_singleton]
    have h := card_le_univ (occupiedFirst G A D (m+1) p.first a.val)
    rw [Fintype.card_fin] at h
    omega
  · rintro (i|j)
    · simpa only [SmallFamilies.atA,inl_mem_disjSum,occupiedFirst_column] using (p.firstCounts i).2
    · have h := p.secondCounts j
      have bd := token_class_bound G A D (D-m) p.second j
      simp only [SmallFamilies.atA,inr_mem_disjSum,mem_singleton]
      have eq : (univ.filter (fun a => j=p.left a)).card=(univ.filter (fun a => p.left a=j)).card := by
        congr 1; ext a; simp [eq_comm]
      omega
  · intro t
    have h := (info t).2.1
    rw [Fintype.card_coe]
    omega

end Conformability.BipartiteAuxiliary
