import Conformability.RestrictedCenterEdges

namespace Conformability.CrossingSelection
open SimpleGraph Finset
open scoped Classical

variable {Y W C : Type*} [Fintype Y] [Fintype W] [Fintype C] [DecidableEq C] [Nonempty C]

/-- Simultaneously color the remaining stars from exceptional centers into
the cores. At each center the used colors are exactly its residual palette.
At every core vertex the chosen colors are distinct and avoid its forbidden
set, including its initial omissions and both labels of every reserved path. -/
theorem assign_boundary_stars (N : Y → Finset W) (P : Y → Finset C) (F : W → Finset C)
    (a b : ℕ) (exactRows : ∀ y, (N y).card=(P y).card)
    (rowMiss : ∀ w, (F w).card≤a) (colMiss : ∀ i, (univ.filter (fun w => i∈F w)).card≤b)
    (room : ∀ y, a+b+2*Fintype.card Y<(P y).card) :
    ∃ g : ∀ y, ↥(N y) ≃ ↥(P y), (∀ y w, (g y w).val∉F w.val) ∧
      ∀ y z (v : N y) (w : N z), v.val=w.val → (g y v).val=(g z w).val → y=z := by
  classical
  have build (S : Finset Y) : ∃ f : Y → W → C,
      (∀ y∈S, ∀ w∈N y, f y w∈P y ∧ f y w∉F w) ∧
      (∀ y∈S, ∀ u∈N y, ∀ v∈N y, f y u=f y v → u=v) ∧
      ∀ y∈S, ∀ z∈S, ∀ w∈N y, w∈N z → f y w=f z w → y=z := by
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ _ => Classical.arbitrary _,by simp,by simp,by simp⟩
    | @insert y S fresh ih =>
      obtain ⟨f,ok,row,col⟩ := ih
      let old (w : W) := (S.filter (fun z => w∈N z)).image (fun z => f z w)
      let ban (w : W) := F w∪old w
      have perW (w : W) : (ban w).card≤a+S.card := (card_union_le ..).trans
        (Nat.add_le_add (rowMiss w) (card_image_le.trans (card_le_card (filter_subset ..))))
      have perC (i : C) : (univ.filter (fun w => i∈ban w)).card≤b+S.card := by
        let hit (z : Y) := (N z).filter (fun w => f z w=i)
        have n (z) (hz : z∈S) : (hit z).card≤1 := card_le_one.mpr (fun x hx w hw =>
          row z hz _ (mem_filter.mp hx).1 _ (mem_filter.mp hw).1 ((mem_filter.mp hx).2.trans (mem_filter.mp hw).2.symm))
        have sub : univ.filter (fun w => i∈ban w) ⊆ univ.filter (fun w => i∈F w) ∪ S.biUnion hit := by
          intro w hw
          rcases mem_union.mp (mem_filter.mp hw).2 with first|second
          · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,first⟩)
          · obtain ⟨z,hz,eq⟩ := mem_image.mp second
            exact mem_union_right _ (mem_biUnion.mpr ⟨z,(mem_filter.mp hz).1,mem_filter.mpr ⟨(mem_filter.mp hz).2,eq⟩⟩)
        have total := (card_biUnion_le (s:=S) (t:=hit)).trans (sum_le_sum n)
        simp only [sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at total
        exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add (colMiss i) total))
      let avail (w : N y) := restrictedRows (P y) (ban w.val)ᶜ
      have rb (w : N y) : (P y).card-(avail w).card≤a+S.card := by
        have h := restricted_rows_missing (P y) (ban w.val)ᶜ
        rw [←card_compl,compl_compl] at h
        exact h.trans (perW _)
      have cb (i : P y) : (univ.filter (fun w : N y => i∉avail w)).card≤b+S.card := by
        let bad := univ.filter (fun w : N y => i∉avail w)
        have sub : bad.map (Function.Embedding.subtype (·∈N y))⊆univ.filter (fun w => i.val∈ban w) := by
          intro w hw
          obtain ⟨v,hv,rfl⟩ := mem_map.mp hw
          exact mem_filter.mpr ⟨mem_univ _,by simpa [avail,restrictedRows] using (mem_filter.mp hv).2⟩
        exact (card_map _).symm.le.trans ((card_le_card sub).trans (perC _))
      obtain ⟨p,hp⟩ := hall_of_bounded_omissions avail (a+S.card) (b+S.card)
        (by simpa using (exactRows y).le) (by simpa only [Fintype.card_coe] using rb) cb
        (by rw [Fintype.card_coe];have := room y;have := card_le_univ S;omega)
      let g (z : Y) (w : W) := if z=y then (if h : w∈N y then (p ⟨w,h⟩).val else Classical.arbitrary C) else f z w
      have next (w : W) (h : w∈N y) : g y w=(p ⟨w,h⟩).val := by simp [g,h]
      have prev (z) (hz : z∈S) (w) : g z w=f z w := by simp [g,show z≠y from fun e => fresh (e ▸ hz)]
      have good (w : N y) : (p w).val∉ban w.val := by simpa [avail,restrictedRows] using hp w
      have different (z) (hz : z∈S) (w) (wy : w∈N y) (wz : w∈N z) : g y w≠g z w := by
        rw [next _ wy,prev _ hz]
        exact fun e => good ⟨w,wy⟩ (mem_union_right _ (mem_image.mpr ⟨z,mem_filter.mpr ⟨hz,wz⟩,e.symm⟩))
      refine ⟨g,?_,?_,?_⟩
      · intro z hz w hw
        rcases mem_insert.mp hz with rfl|prior
        · rw [next _ hw]
          exact ⟨(p ⟨w,hw⟩).property,fun bad => good ⟨w,hw⟩ (mem_union_left _ bad)⟩
        · rw [prev _ prior];exact ok _ prior _ hw
      · intro z hz u hu v hv eq
        rcases mem_insert.mp hz with rfl|prior
        · rw [next _ hu,next _ hv] at eq
          exact congrArg Subtype.val (p.injective (Subtype.ext eq))
        · rw [prev _ prior,prev _ prior] at eq
          exact row _ prior _ hu _ hv eq
      · intro z hz t ht w wz wt eq
        rcases mem_insert.mp hz with rfl|pz <;> rcases mem_insert.mp ht with rfl|pt
        · rfl
        · exact (different _ pt w wz wt eq).elim
        · exact (different _ pz w wt wz eq.symm).elim
        · rw [prev _ pz,prev _ pt] at eq
          exact col _ pz _ pt _ wz wt eq
  obtain ⟨f,allowed,row,col⟩ := build univ
  let g (y : Y) (w : N y) : P y := ⟨f y w.val,(allowed y (mem_univ _) w.val w.property).1⟩
  have inj (y : Y) : Function.Injective (g y) := fun x z eq => Subtype.ext
    (row _ (mem_univ _) _ x.property _ z.property (congrArg Subtype.val eq))
  let p (y : Y) := Equiv.ofBijective (g y) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨inj y,by simpa only [Fintype.card_coe] using exactRows y⟩)
  refine ⟨p,fun y w => (allowed y (mem_univ _) w.val w.property).2,?_⟩
  intro y z v w eq fEq
  change f y v.val=f z w.val at fEq
  exact col y (mem_univ _) z (mem_univ _) v.val v.property (eq ▸ w.property) (fEq.trans (congrArg (f z) eq.symm))
end Conformability.CrossingSelection
