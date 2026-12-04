import Conformability.TwoCoreCrossings

namespace Conformability.CrossingSelection
open SimpleGraph Finset
open scoped Classical
open private inclusion from Conformability.TwoCoreCrossings
open private Route.edges Route.firstNext Route.lastPrev leftSite midSite rightSite left_incidence right_incidence
  from Conformability.CrossingPathSelection

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- An actual crossing, together with its two enlarged-core endpoints. -/
structure MarkedCrossing (G : SimpleGraph V) (A B : Finset V) where
  path : CrossingPathEdges G
  start : A
  finish : B
  left : ∀ e a, path.Uses e → (a.val ∈ e.val ↔ start=a ∧ e=path.first)
  right : ∀ e b, path.Uses e → (b.val ∈ e.val ↔ finish=b ∧ e=path.last)

private noncomputable def ofRoute {A B T : Finset V} (at' : Disjoint A T) (ab : Disjoint A B)
    (tb : Disjoint T B) (r : Route A T B) (good : r.Valid (inclusion A T B at' ab tb) G) :
    MarkedCrossing G A B := by
  let host := inclusion A T B at' ab tb
  exact ⟨Route.edges r host good,r.start,r.finish,fun e a he => left_incidence r host good e a he,
    fun e b he => right_incidence r host good e b he⟩

private theorem next_neighbor {A B : Finset V} {n z : ℕ} (F : Family G A B n)
    (T : Finset V) (t : V) (load : (univ.filter (fun j => (F.path j).Touches t)).card≤z)
    (f : Fin n → V) (W : Finset V) (room : W.card+z < (G.neighborFinset t ∩ T).card) :
    ∃ w ∈ T, G.Adj t w ∧ w∉W ∧ ∀ j, (F.path j).Touches t → f j≠w := by
  classical
  let touched := univ.filter (fun j => (F.path j).Touches t)
  let bad := W ∪ touched.image f
  have count : bad.card≤W.card+z := (card_union_le ..).trans (Nat.add_le_add_left (card_image_le.trans load) _)
  have no : ¬ (G.neighborFinset t∩T) ⊆ bad := fun h => (room.not_ge ((card_le_card h).trans count))
  obtain ⟨w,hw,free⟩ := Finset.not_subset.mp no
  obtain ⟨adj,wt⟩ := mem_inter.mp hw
  refine ⟨w,wt,(G.mem_neighborFinset _ _).mp adj,fun ww => free (mem_union_left _ ww),?_⟩
  intro j hj same
  exact free (mem_union_right _ (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩,same⟩))

/-- If a surviving center exists, choose its two incident edges outside
all old path edges. A surviving direct edge can coincide with at most
one old path. All vertices of the chosen crossing avoid the deleted set. -/
theorem one_marked_crossing {A B T : Finset V} (at' : Disjoint A T) (ab : Disjoint A B)
    (tb : Disjoint T B) {n ℓ : ℕ} (F : Family G A B n)
    (oldLeft : ∀ j e a, (F.path j).Uses e → (a.val ∈ e.val ↔ F.start j=a ∧ e=(F.path j).first))
    (oldRight : ∀ j e b, (F.path j).Uses e → (b.val ∈ e.val ↔ F.finish j=b ∧ e=(F.path j).last))
    (load : ∀ t∈T, (univ.filter (fun j => (F.path j).Touches t)).card ≤ ℓ)
    (W : Finset V) (leftRoom : ∀ t∈T, W.card+ℓ < (G.neighborFinset t∩A).card)
    (rightRoom : ∀ t∈T, W.card+ℓ < (G.neighborFinset t∩B).card)
    (crossing : (∃ a∈A, ∃ b∈B, a∉W ∧ b∉W ∧ G.Adj a b) ∨ ∃ t∈T, t∉W) :
    ∃ p : MarkedCrossing G A B, (∀ v, p.path.Touches v → v∉W) ∧
      (univ.filter fun j => ∃ e, p.path.Uses e ∧ (F.path j).Uses e).card ≤ 1 := by
  classical
  let host := inclusion A T B at' ab tb
  rcases crossing with ⟨a,ha,b,hb,aw,bw,edge⟩|⟨t,ht,tw⟩
  · let r : Route A T B := ⟨⟨a,ha⟩,none,⟨b,hb⟩⟩
    have vr : r.Valid host G := ⟨edge,edge⟩
    let p := ofRoute at' ab tb r vr
    have ends : p.path.first=p.path.last := rfl
    refine ⟨p,?_,?_⟩
    · intro v touch
      change v ∈ s(a,b) ∨ v ∈ s(a,b) at touch
      rcases (Sym2.mem_iff.mp (touch.elim id id)) with rfl|rfl <;> assumption
    · apply card_le_one.mpr
      intro j hj k hk
      obtain ⟨e,he,old⟩ := (mem_filter.mp hj).2
      obtain ⟨e',he',old'⟩ := (mem_filter.mp hk).2
      have uniq (f : G.edgeSet) (u : p.path.Uses f) : f=p.path.last := u.elim (fun h => h.trans ends) id
      exact F.edgeDisjoint j k e old ((uniq _ he).trans (uniq _ he').symm ▸ old')
  · obtain ⟨a,ha,ta,aw,avoidA⟩ := next_neighbor F A t (load t ht) (fun j => (F.start j).val) W (leftRoom t ht)
    obtain ⟨b,hb,tb',bw,avoidB⟩ := next_neighbor F B t (load t ht) (fun j => (F.finish j).val) W (rightRoom t ht)
    let r : Route A T B := ⟨⟨a,ha⟩,some ⟨t,ht⟩,⟨b,hb⟩⟩
    have vr : r.Valid host G := ⟨ta.symm,tb'⟩
    let p := ofRoute at' ab tb r vr
    refine ⟨p,?_,?_⟩
    · intro v touch
      change v∈s(a,t) ∨ v∈s(t,b) at touch
      rcases touch with h|h <;> rcases Sym2.mem_iff.mp h with rfl|rfl <;> assumption
    · have empty : (univ.filter fun j => ∃ e, p.path.Uses e ∧ (F.path j).Uses e)=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro j hj
        obtain ⟨f,used,old⟩ := (mem_filter.mp hj).2
        rcases used with rfl|rfl
        · have eq := ((oldLeft j _ ⟨a,ha⟩ old).mp (Sym2.mem_mk_left _ _)).1
          exact avoidA j ((F.path j).touches_of_use old (Sym2.mem_mk_right _ _)) (congrArg Subtype.val eq)
        · have eq := ((oldRight j _ ⟨b,hb⟩ old).mp (Sym2.mem_mk_right _ _)).1
          exact avoidB j ((F.path j).touches_of_use old (Sym2.mem_mk_left _ _)) (congrArg Subtype.val eq)
      rw [empty,card_empty];omega
end Conformability.CrossingSelection
