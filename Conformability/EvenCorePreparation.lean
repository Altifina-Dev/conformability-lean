import Conformability.EvenCoreSupport
import Conformability.OddCorePreparation

/-! Boundary preparation of an even core from its conformability, Lemma 5.3. -/

namespace Conformability

open Finset SimpleGraph
open scoped Classical
open private splitDegree from Conformability.OddCorePreparation

variable {S U : Type*} [Fintype S] [Fintype U]
variable {G : SimpleGraph (S ⊕ U)} [DecidableRel G.Adj] {D : ℕ}

noncomputable def singletonColors (c : (shoreGraph G).Coloring (Fin (D+1))) :=
  univ.filter (fun i => colorClassSize (fun v => c v) i = 1)

/-- The boundary preparation of the even core keeps the actual labels on cut edges and
private leaves. Its inner palettes are obtained by removing these labels and the vertex color. -/
structure EvenCorePreparation (G : SimpleGraph (S ⊕ U)) [DecidableRel G.Adj] (D : ℕ) where
  inner : (shoreGraph G).Coloring (Fin (D+1))
  atMostTwo : ∀ i, colorClassSize (fun v => inner v) i ≤ 2
  col : G.Coloring (Fin (D+1))
  agrees : ∀ s, col (.inl s) = inner s
  exteriorInjective : Function.Injective (fun u => col (.inr u))
  boundary : CoreBoundaryEdge G D → Fin (D+1)
  assignment : BoundaryAssignment (fun e => inner (coreBoundaryInner e)) (singletonColors inner) boundary
  boundaryOuterProper : ∀ p : CrossingAt G, boundary (.inl p) ≠ col (.inr p.val.2)

noncomputable def EvenCorePreparation.palette (p : EvenCorePreparation G D) (s : S) :=
  (insert (p.inner s) (coreOmissions p.boundary s))ᶜ

/-- The actual pairs and singleton groups can be extended over all boundary and private
edges and the exterior vertices under precisely the large-star exception of Lemma 5.3. -/
theorem even_core_preparation (G : SimpleGraph (S ⊕ U)) [DecidableRel G.Adj]
    (D : ℕ) (cap : ∀ v, G.degree v ≤ D) (order : Fintype.card S + Fintype.card U + 1 ≤ 2*D)
    (large : D+1 ≤ Fintype.card S) (even : Even (Fintype.card S))
    (conf : Conformable (shoreGraph G) D) (room : Fintype.card S + deficiency (shoreGraph G) D ≤ 2*(D+1))
    (small : deficiency (shoreGraph G) D + 1 ≤ D) (cut : Fintype.card (CrossingAt G)+2 ≤ D)
    (noStar : Fintype.card S + deficiency (shoreGraph G) D = 2*(D+1) →
      D+1 ≤ 2*deficiency (shoreGraph G) D → ∀ u,
      (univ.filter (fun e : CoreBoundaryEdge G D => boundaryOuter e = some u)).card ≠
        Fintype.card (CoreBoundaryEdge G D)) : Nonempty (EvenCorePreparation G D) := by
  classical
  let J := shoreGraph G
  let E := CoreBoundaryEdge G D
  let atS : E → S := coreBoundaryInner
  have Jcap (s : S) : J.degree s ≤ D := by
    change (shoreGraph G).degree s ≤ D
    have := splitDegree G s
    have := cap (.inl s)
    omega
  have row (s : S) : (univ.filter (fun e => atS e = s)).card = D-J.degree s :=
    coreBoundary_fiber_card G cap s
  have total : Fintype.card E = deficiency J D := by
    have count := sum_card_fiberwise_eq_card_filter (univ : Finset E) (univ : Finset S) atS
    simp at count
    rw [← count]
    exact sum_congr rfl fun s _ => row s
  obtain ⟨base,single,_,empty,sz⟩ :=
    even_core_pair_classes J D conf even Jcap room (by change deficiency (shoreGraph G) D ≤ _; omega)
  obtain ⟨c,same,support⟩ := even_core_supported_pairs J D base Jcap large sz single
  have sizes (i) : colorClassSize (fun v => c v) i = colorClassSize (fun v => base v) i := same i
  let I := singletonColors c
  have scount : I.card = deficiency J D := by
    rw [classesOfSize_eq_card] at single
    change (univ.filter (fun i => colorClassSize (fun v => c v) i = 1)).card = _
    simpa only [sizes] using single
  have allow (i : Fin (D+1)) (hi : i ∈ I) : ∃ e : E, c (atS e) ≠ i := by
    obtain ⟨v,hv,avoid⟩ := support i (mem_filter.mp hi).2
    have hpos : 0 < (univ.filter (fun e => atS e = v)).card := by rw [row]; omega
    obtain ⟨e,he⟩ := card_pos.mp hpos
    exact ⟨e,((mem_filter.mp he).2.symm ▸ avoid)⟩
  obtain ⟨col,label,agrees,vinj,a,bproper⟩ := (graph_boundary_extension_iff G
    (Sigma.fst : CorePrivateLeaf G D → S) c I (scount.trans total.symm)
    (by simp only [Fintype.card_fin]; omega) (by simp only [Fintype.card_fin]; omega) allow).mpr (by
      intro u hit
      by_cases few : 2*deficiency J D < D+1
      · let N := univ.filter (fun s : S => G.Adj (.inl s) (.inr u))
        have inj : N ↪ CrossingAt G := ⟨fun s => ⟨(s.val,u),(mem_filter.mp s.property).2⟩,
          fun _ _ h => Subtype.ext (congrArg (fun p : CrossingAt G => p.val.1) h)⟩
        have hN : N.card ≤ Fintype.card E := by
          have h := Fintype.card_le_of_embedding inj
          rw [Fintype.card_coe] at h
          exact h.trans (Fintype.card_le_of_injective (Sum.inl : CrossingAt G → E) Sum.inl_injective)
        have bound := card_union_le I (N.image c)
        have other : (N.image c).card ≤ N.card := card_image_le
        have space : (I ∪ N.image c).card < (univ : Finset (Fin (D+1))).card := by
          simp only [card_univ,Fintype.card_fin]
          omega
        obtain ⟨i,_,hi⟩ := exists_mem_notMem_of_card_lt_card space
        exact ⟨i,fun mem => hi (mem_union_left _ mem),fun s adj eq =>
          hi (mem_union_right _ (mem_image.mpr ⟨s,mem_filter.mpr ⟨mem_univ _,adj⟩,eq.symm⟩))⟩
      · have strict : Fintype.card S + deficiency (shoreGraph G) D < 2*(D+1) :=
          lt_of_le_of_ne room (fun eq => noStar eq (Nat.le_of_not_gt few) u hit)
        have unused : 0 < classesOfSize base 0 := by
          rw [empty]
          change 0 < D+1-(Fintype.card S + deficiency (shoreGraph G) D)/2
          omega
        rw [classesOfSize_eq_card] at unused
        obtain ⟨i,hi⟩ := card_pos.mp unused
        have zero : colorClassSize (fun v => c v) i = 0 := (sizes i).trans (mem_filter.mp hi).2
        refine ⟨i,fun hi => ?_,fun s _ eq => ?_⟩
        · have one : colorClassSize (fun v => c v) i = 1 := (mem_filter.mp hi).2
          omega
        · have pos : 0 < colorClassSize (fun v => c v) i :=
            card_pos.mpr ⟨s,mem_filter.mpr ⟨mem_univ _,eq.symm⟩⟩
          omega)
  exact ⟨⟨c,fun i => (sizes i).trans_le (sz i),col,agrees,vinj,label,a,bproper⟩⟩

/-- The remaining inner palettes have the correct degree, exclude at most the total
deficiency plus one per vertex, and miss each color at zero or two vertices. -/
theorem EvenCorePreparation.palette_counts (p : EvenCorePreparation G D)
    (cap : ∀ v, G.degree v ≤ D) (even : Even (Fintype.card S)) :
    (∀ s, (p.palette s).card = (shoreGraph G).degree s ∧
      D+1 - (p.palette s).card ≤ deficiency (shoreGraph G) D + 1) ∧
    ∀ i, Even ((univ.filter (fun s => i ∈ p.palette s)).card) ∧
      (univ.filter (fun s => i ∉ p.palette s)).card ≤ 2 := by
  classical
  let O := coreOmissions p.boundary
  have avoids (s : S) : p.inner s ∉ O s := by
    intro hit
    obtain ⟨e,he,eq⟩ := mem_image.mp hit
    exact p.assignment.proper e (eq.trans (congrArg (fun t => p.inner t) (mem_filter.mp he).2.symm))
  constructor
  · intro s
    have row : (O s).card = D-(shoreGraph G).degree s :=
      (card_image_of_injective _ p.assignment.inj).trans (coreBoundary_fiber_card G cap s)
    have bound := splitDegree G s
    have ds := cap (.inl s)
    have individual : D-(shoreGraph G).degree s ≤ deficiency (shoreGraph G) D :=
      single_le_sum (f := fun v => D-(shoreGraph G).degree v) (fun _ _ => Nat.zero_le _) (mem_univ s)
    change (insert (p.inner s) (O s))ᶜ.card = _ ∧ D+1-(insert (p.inner s) (O s))ᶜ.card ≤ _
    rw [card_compl,card_insert_of_notMem (avoids s),Fintype.card_fin,row]
    omega
  intro i
  let A := univ.filter (fun s => p.inner s = i)
  let B := univ.filter (fun s => i ∈ O s)
  let M := univ.filter (fun s => i ∉ p.palette s)
  have missing : M = A ∪ B := by
    ext s
    simp [M,A,B,palette,O,eq_comm]
    tauto
  have dis : Disjoint A B := disjoint_left.mpr fun s hs h =>
    avoids s ((mem_filter.mp hs).2.symm ▸ (mem_filter.mp h).2)
  have col : B.card = if A.card = 1 then 1 else 0 := by
    by_cases one : A.card = 1
    · have hI : i ∈ singletonColors p.inner := mem_filter.mpr ⟨mem_univ _,one⟩
      obtain ⟨e,he⟩ := p.assignment.onto _ hI
      have eq : B = {coreBoundaryInner e} := by
        ext s
        simp only [B,O,coreOmissions,mem_filter,mem_univ,true_and,mem_image,mem_singleton]
        constructor
        · rintro ⟨f,hf,lf⟩
          exact hf.symm.trans (congrArg coreBoundaryInner (p.assignment.inj (lf.trans he.symm)))
        · rintro rfl; exact ⟨e,rfl,he⟩
      simp [one,eq]
    · have none : B = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro s hs
        obtain ⟨e,_,eq⟩ := mem_image.mp (mem_filter.mp hs).2
        have hI : i ∈ singletonColors p.inner := eq ▸ p.assignment.mem e
        have one' : colorClassSize (fun v => p.inner v) i = 1 := (mem_filter.mp hI).2
        exact one one'
      simp [one,none]
  have size := congrArg Finset.card missing
  rw [card_union_of_disjoint dis,col] at size
  have ca : A.card ≤ 2 := p.atMostTwo i
  have parity : Even M.card := by
    rw [Nat.even_iff]
    split at size <;> omega
  have requests : univ.filter (fun s => i ∈ p.palette s) = Mᶜ := by ext s; simp [M]
  rw [requests,card_compl]
  change Even (Fintype.card S - M.card) ∧ M.card ≤ 2
  have a := Nat.even_iff.mp even
  have b := Nat.even_iff.mp parity
  exact ⟨Nat.even_iff.mpr (by omega),by split at size <;> omega⟩

end Conformability
