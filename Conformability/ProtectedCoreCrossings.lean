import Conformability.TwoCoreCrossings

namespace Conformability.CrossingSelection
open SimpleGraph Finset
open scoped Classical
open private inclusion side_neighbors load_bound from Conformability.TwoCoreCrossings
open private leftSite midSite rightSite from Conformability.CrossingPathSelection

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Mask the edges meeting the high stars for the selection, after computing
capacity in the original graph. Thus the original paths avoid every removed
star and the vertex-load bound holds throughout the host. -/
theorem protected_small_deficiency_crossings {D ℓ r : ℕ} (cap : ∀ v, G.degree v≤D)
    (order : Fintype.card V+1≤2*D) (A B Y T : Finset V)
    (ab : Disjoint A B) (ay : Disjoint A Y) (by' : Disjoint B Y) (cover : A∪B∪Y=univ)
    (largeA : 9*D≤10*A.card) (largeB : 9*D≤10*B.card) (small : deficiency G D<D)
    (eligible : T⊆Y) (cost : ∀ v∈Y\T, ℓ≤D-G.degree v) (scale : 2*D+3*ℓ≤2*ℓ*ℓ)
    (leftRoom : ∀ t∈T, ℓ≤(G.neighborFinset t∩A).card)
    (rightRoom : ∀ t∈T, ℓ≤(G.neighborFinset t∩B).card)
    (leftLoad : ∀ a∈A, (G.neighborFinset a\A).card≤r)
    (rightLoad : ∀ b∈B, (G.neighborFinset b\B).card≤r) (lr : ℓ≤r) :
    ∃ F : Family G A B D,
      (∀ j e a, (F.path j).Uses e → (a.val ∈ e.val ↔ F.start j=a ∧ e=(F.path j).first)) ∧
      (∀ j e b, (F.path j).Uses e → (b.val ∈ e.val ↔ F.finish j=b ∧ e=(F.path j).last)) ∧
      (∀ t∈T, (univ.filter (fun j => (F.path j).Touches t)).card≤ℓ) ∧
      (∀ j v, (F.path j).Touches v → v∈A∪B∪T) ∧
      ∀ v, (univ.filter (fun j => (F.path j).Touches v)).card≤r := by
  classical
  let W := A∪B∪T
  let H : SimpleGraph V := ⟨fun x y => G.Adj x y ∧ x∈W ∧ y∈W,
    ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩,⟨fun _ h => h.1.ne rfl⟩⟩
  let inc := inclusion A T B (ay.mono_right eligible) ab (by'.symm.mono_left eligible)
  have ah (a : A) : a.val∈W := mem_union_left _ (mem_union_left _ a.property)
  have bh (b : B) : b.val∈W := mem_union_left _ (mem_union_right _ b.property)
  have th (t : T) : t.val∈W := mem_union_right _ t.property
  have aa (a : A) (b : B) : H.Adj (inc (leftSite a)) (inc (rightSite b)) ↔ G.Adj a.val b.val :=
    ⟨And.left,fun e => ⟨e,ah a,bh b⟩⟩
  have at' (a : A) (t : T) : H.Adj (inc (leftSite a)) (inc (midSite t)) ↔ G.Adj t.val a.val :=
    ⟨fun e => e.1.symm,fun e => ⟨e.symm,ah a,th t⟩⟩
  have tb (t : T) (b : B) : H.Adj (inc (midSite t)) (inc (rightSite b)) ↔ G.Adj t.val b.val :=
    ⟨And.left,fun e => ⟨e,th t,bh b⟩⟩
  let _ : DecidableRel H.Adj := Classical.decRel _
  let bound := crossing_path_capacity G cap order A B Y T ab ay by' cover largeA largeB small eligible cost scale
  have supply : D≤(∑ a : A, (univ.filter fun b : B => H.Adj (inc (leftSite a)) (inc (rightSite b))).card)+∑ _ : T, ℓ := by
    simp only [aa,side_neighbors,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
    rw [sum_coe_sort A (fun x => (G.neighborFinset x∩B).card)]
    simpa only [ShoreCount.links,Nat.cast_id,Nat.mul_comm ℓ] using bound
  obtain ⟨F,L,R,Tload⟩ := select (G:=H) inc (fun _ => ℓ) D
    (fun t => by simp only [at',side_neighbors];exact leftRoom t t.property)
    (fun t => by simp only [tb,side_neighbors];exact rightRoom t t.property) supply
  have hG : H≤G := fun _ _ e => e.1
  let lift (e : H.edgeSet) : G.edgeSet := ⟨e.val,SimpleGraph.edgeSet_mono hG e.property⟩
  have inj : Function.Injective lift := fun _ _ h => Subtype.ext (congrArg (fun t : G.edgeSet => t.val) h)
  let path (j : Fin D) : CrossingPathEdges G := ⟨lift (F.path j).first,lift (F.path j).last,(F.path j).meet⟩
  have used (j : Fin D) (e : G.edgeSet) (h : (path j).Uses e) : ∃ f : H.edgeSet, lift f=e ∧ (F.path j).Uses f := by
    rcases h with rfl|rfl
    · exact ⟨_,rfl,Or.inl rfl⟩
    · exact ⟨_,rfl,Or.inr rfl⟩
  let Q : Family G A B D := ⟨path,F.start,F.finish,fun i j e p q => by
    obtain ⟨f,fe,pf⟩ := used _ _ p
    obtain ⟨g,ge,pg⟩ := used _ _ q
    exact F.edgeDisjoint i j f pf (inj (fe.trans ge.symm) ▸ pg)⟩
  have left (j : Fin D) (e : G.edgeSet) (a : A) (he : (Q.path j).Uses e) :
      a.val∈e.val ↔ Q.start j=a ∧ e=(Q.path j).first := by
    obtain ⟨f,rfl,hf⟩ := used j e he
    exact (L j f a hf).trans (and_congr_right (fun _ => inj.eq_iff.symm))
  have right (j : Fin D) (e : G.edgeSet) (b : B) (he : (Q.path j).Uses e) :
      b.val∈e.val ↔ Q.finish j=b ∧ e=(Q.path j).last := by
    obtain ⟨f,rfl,hf⟩ := used j e he
    exact (R j f b hf).trans (and_congr_right (fun _ => inj.eq_iff.symm))
  have inside (e : H.edgeSet) (v : V) (hv : v∈e.val) : v∈W := by
    obtain ⟨w,eq⟩ := Sym2.mem_iff_exists.mp hv
    have adj : H.Adj v w := H.mem_edgeSet.mp (eq ▸ e.property)
    exact adj.2.1
  have guard (j : Fin D) (v : V) (hv : (Q.path j).Touches v) : v∈W :=
    hv.elim (fun h => inside (F.path j).first v h) (fun h => inside (F.path j).last v h)
  refine ⟨Q,left,right,fun t ht => Tload ⟨t,ht⟩,guard,?_⟩
  intro v
  by_cases vw : v∈W
  · rcases mem_union.mp vw with abv|vt
    · rcases mem_union.mp abv with va|vb
      · let a : A := ⟨v,va⟩
        have ss : univ.filter (fun j => (Q.path j).Touches v) ⊆ univ.filter (fun j => Q.start j=a) := by
          intro j hj
          rcases (mem_filter.mp hj).2 with first|last
          · exact mem_filter.mpr ⟨mem_univ _,((left j _ a (Or.inl rfl)).mp first).1⟩
          · exact mem_filter.mpr ⟨mem_univ _,((left j _ a (Or.inr rfl)).mp last).1⟩
        apply (card_le_card ss).trans
        apply (load_bound G A Q.start (fun j => (Q.path j).first) _ _ a).trans (leftLoad v va)
        · exact fun j k eq => Q.edgeDisjoint j k _ (Or.inl rfl) (Or.inl eq)
        · exact fun j w => (left j _ w (Or.inl rfl)).trans (and_iff_left rfl)
      · let b : B := ⟨v,vb⟩
        have ss : univ.filter (fun j => (Q.path j).Touches v) ⊆ univ.filter (fun j => Q.finish j=b) := by
          intro j hj
          rcases (mem_filter.mp hj).2 with first|last
          · exact mem_filter.mpr ⟨mem_univ _,((right j _ b (Or.inl rfl)).mp first).1⟩
          · exact mem_filter.mpr ⟨mem_univ _,((right j _ b (Or.inr rfl)).mp last).1⟩
        apply (card_le_card ss).trans
        apply (load_bound G B Q.finish (fun j => (Q.path j).last) _ _ b).trans (rightLoad v vb)
        · exact fun j k eq => Q.edgeDisjoint j k _ (Or.inr rfl) (Or.inr eq)
        · exact fun j w => (right j _ w (Or.inr rfl)).trans (and_iff_left rfl)
    · exact (Tload ⟨v,vt⟩).trans lr
  · have eq : univ.filter (fun j => (Q.path j).Touches v)=∅ :=
      eq_empty_iff_forall_notMem.mpr fun j hv => vw (guard j v (mem_filter.mp hv).2)
    rw [eq,card_empty];omega
end Conformability.CrossingSelection
