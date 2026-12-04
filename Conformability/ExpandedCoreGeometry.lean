import Conformability.TwoCoreCrossings
import Conformability.SeparatorSwap

namespace Conformability.CrossingSelection
open SimpleGraph Finset
open scoped Classical
open private cls sz from Conformability.SeparatorSwap

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Every independent color class is small when two almost-complete cores
cover all but a small exceptional set. -/
theorem class_bound_from_dense_cores {D a : ℕ} (c : G.Coloring (Fin (D+1)))
    (A B U : Finset V) (cover : A∪B∪U=univ) (as : A.card≤D+a) (bs : B.card≤D+a) (us : U.card≤a)
    (left : ∀ v∈A, D ≤ (G.neighborFinset v∩A).card+a)
    (right : ∀ v∈B, D ≤ (G.neighborFinset v∩B).card+a) (i : Fin (D+1)) :
    sz c i≤5*a := by
  classical
  let I := cls c i
  have shore (S : Finset V) (size : S.card≤D+a) (internal : ∀ v∈S, D≤(G.neighborFinset v∩S).card+a) :
      (I∩S).card≤2*a := by
    by_cases non : (I∩S).Nonempty
    · obtain ⟨v,hv⟩ := non
      obtain ⟨vi,vs⟩ := mem_inter.mp hv
      have dis : Disjoint (I∩S) (G.neighborFinset v∩S) := Finset.disjoint_left.mpr fun w wi wn =>
        c.valid ((G.mem_neighborFinset _ _).mp (mem_inter.mp wn).1)
          ((mem_filter.mp vi).2.trans (mem_filter.mp (mem_inter.mp wi).1).2.symm)
      have inc : (I∩S)∪(G.neighborFinset v∩S) ⊆ S := union_subset inter_subset_right inter_subset_right
      have bound := card_le_card inc
      rw [card_union_of_disjoint dis] at bound
      have := internal v vs;omega
    · have eq := not_nonempty_iff_eq_empty.mp non
      rw [eq,card_empty];omega
  have al := shore A as left
  have bl := shore B bs right
  have ul : (I∩U).card≤a := (card_le_card inter_subset_right).trans us
  have unionEq : (I∩A)∪(I∩B)∪(I∩U)=I := by rw [←inter_union_distrib_left,←inter_union_distrib_left,cover,inter_univ]
  have sum := card_union_le ((I∩A)∪(I∩B)) (I∩U)
  rw [unionEq] at sum
  have := card_union_le (I∩A) (I∩B)
  change I.card≤5*a;omega

/-- Move a surviving exceptional vertex with too few neighbors in one
original core to the other. The enlarged shores have uniformly bounded
external degree, and every remaining center has enough edges to both
original cores. -/
theorem enlarge_small_deficiency_cores (D a t h : ℕ) (A B U U₀ : Finset V)
    (ab : Disjoint A B) (au : Disjoint A U) (bu : Disjoint B U) (high : U₀⊆U)
    (cover : A∪B∪U=univ) (small : U.card≤a) (cap : ∀ v, G.degree v≤D)
    (full : ∀ v∈U\U₀, D≤G.degree v+h) (scale : 2*t+a+h≤D)
    (left : ∀ v∈A, D≤(G.neighborFinset v∩A).card+a)
    (right : ∀ v∈B, D≤(G.neighborFinset v∩B).card+a) :
    ∃ A' B' T : Finset V, A⊆A' ∧ B⊆B' ∧ T⊆U ∧ Disjoint A' B' ∧
      Disjoint A' (U₀∪T) ∧ Disjoint B' (U₀∪T) ∧ Disjoint U₀ T ∧ A'∪B'∪(U₀∪T)=univ ∧
      (∀ v∈A', (G.neighborFinset v\A').card≤a+t) ∧
      (∀ v∈B', (G.neighborFinset v\B').card≤a+t) ∧
      ∀ v∈T, t≤(G.neighborFinset v∩A).card ∧ t≤(G.neighborFinset v∩B).card := by
  classical
  let R := U\U₀
  let L := R.filter (fun v => (G.neighborFinset v∩B).card<t)
  let M := R.filter (fun v => (G.neighborFinset v∩A).card<t)
  let T := R\(L∪M)
  let X := A∪L
  let Z := B∪M
  have allv (v : V) : v∈A ∨ v∈B ∨ v∈U := by
    have := (cover ▸ mem_univ v : v∈A∪B∪U)
    simpa [or_assoc] using this
  have away (x : V) (hx : x∈R) : x∈U ∧ x∉U₀ := mem_sdiff.mp hx
  have dLM : Disjoint L M := by
    apply Finset.disjoint_left.mpr
    intro v vl vm
    obtain ⟨vr,sb⟩ := mem_filter.mp vl
    have sa := (mem_filter.mp vm).2
    let N := G.neighborFinset v
    have sub : N⊆(N∩A)∪(N∩B)∪U := by
      intro w hw
      rcases allv w with a'|b'|u'
      · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hw,a'⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hw,b'⟩))
      · exact mem_union_right _ u'
    have size := (card_le_card sub).trans (card_union_le ..)
    have sum := card_union_le (N∩A) (N∩B)
    have eq : N.card=G.degree v := card_neighborFinset_eq_degree ..
    have := full v vr
    change (N∩B).card<t at sb
    change (N∩A).card<t at sa
    omega
  have lR : L⊆R := filter_subset ..
  have mR : M⊆R := filter_subset ..
  have rU : R⊆U := sdiff_subset
  have tr : T⊆R := sdiff_subset
  have lt' : Disjoint L T := Finset.disjoint_left.mpr fun v vl vt => (mem_sdiff.mp vt).2 (mem_union_left _ vl)
  have mt' : Disjoint M T := Finset.disjoint_left.mpr fun v vm vt => (mem_sdiff.mp vt).2 (mem_union_right _ vm)
  have rh : Disjoint R U₀ := Finset.disjoint_left.mpr fun v vr => (away v vr).2
  have xt : Disjoint X (U₀∪T) := disjoint_union_left.mpr ⟨disjoint_union_right.mpr
    ⟨au.mono_right high,au.mono_right (tr.trans rU)⟩,disjoint_union_right.mpr ⟨rh.mono_left lR,lt'⟩⟩
  have zt : Disjoint Z (U₀∪T) := disjoint_union_left.mpr ⟨disjoint_union_right.mpr
    ⟨bu.mono_right high,bu.mono_right (tr.trans rU)⟩,disjoint_union_right.mpr ⟨rh.mono_left mR,mt'⟩⟩
  have dis : Disjoint X Z := disjoint_union_left.mpr ⟨disjoint_union_right.mpr
    ⟨ab,au.mono_right (mR.trans rU)⟩,disjoint_union_right.mpr ⟨(bu.mono_right (lR.trans rU)).symm,dLM⟩⟩
  have partitionAll : X∪Z∪(U₀∪T)=univ := by
    apply eq_univ_of_forall
    intro v
    rcases allv v with a'|b'|u'
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ a'))
    · exact mem_union_left _ (mem_union_right _ (mem_union_left _ b'))
    · by_cases vh : v∈U₀
      · exact mem_union_right _ (mem_union_left _ vh)
      have vr : v∈R := mem_sdiff.mpr ⟨u',vh⟩
      by_cases vl : v∈L
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _ vl))
      by_cases vm : v∈M
      · exact mem_union_left _ (mem_union_right _ (mem_union_right _ vm))
      exact mem_union_right _ (mem_union_right _ (mem_sdiff.mpr ⟨vr,by simp [vl,vm]⟩))
  have shore (A B X : Finset V) (core : A⊆X) (partition : ∀ v, v∈A ∨ v∈B ∨ v∈U)
      (internal : ∀ v∈A, D≤(G.neighborFinset v∩A).card+a)
      (weak : ∀ v∈X, v∉A → (G.neighborFinset v∩B).card<t)
      (v : V) (vx : v∈X) : (G.neighborFinset v\X).card≤a+t := by
    let N := G.neighborFinset v
    by_cases va : v∈A
    · have s : N\X⊆N\A := fun w hw => mem_sdiff.mpr ⟨(mem_sdiff.mp hw).1,fun h => (mem_sdiff.mp hw).2 (core h)⟩
      have m := card_sdiff_add_card_inter N A
      have h := internal v va
      change D≤(N∩A).card+a at h
      have eq : N.card=G.degree v := card_neighborFinset_eq_degree ..
      have cv := cap v
      exact (card_le_card s).trans (by omega)
    · have inc : N\X⊆(N∩B)∪U := by
        intro w hw
        obtain ⟨wn,wx⟩ := mem_sdiff.mp hw
        rcases (partition w).resolve_left (fun h => wx (core h)) with b'|u'
        · exact mem_union_left _ (mem_inter.mpr ⟨wn,b'⟩)
        · exact mem_union_right _ u'
      have s := (card_le_card inc).trans (card_union_le ..)
      have h := weak v vx va
      change (N∩B).card<t at h
      exact s.trans (by omega)
  refine ⟨X,Z,T,subset_union_left,subset_union_left,tr.trans rU,dis,xt,zt,(rh.mono_left tr).symm,partitionAll,
    shore A B X subset_union_left allv left (fun v vx va => (mem_filter.mp ((mem_union.mp vx).resolve_left va)).2),
    shore B A Z subset_union_left (fun v => by have := allv v;tauto) right
      (fun v vx vb => (mem_filter.mp ((mem_union.mp vx).resolve_left vb)).2),?_⟩
  intro v vt
  obtain ⟨vr,nm⟩ := mem_sdiff.mp vt
  constructor
  · by_contra! h;exact nm (mem_union_right _ (mem_filter.mpr ⟨vr,h⟩))
  · by_contra! h;exact nm (mem_union_left _ (mem_filter.mpr ⟨vr,h⟩))
end Conformability.CrossingSelection
