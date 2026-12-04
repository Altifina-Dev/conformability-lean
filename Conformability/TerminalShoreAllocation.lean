import Conformability.TerminalTriples

namespace Conformability
open SimpleGraph Finset
open scoped Classical

private theorem allocate_disjoint_shores {V U : Type*} [Fintype V] [Fintype U]
    (side : U → Bool) (A B : Finset V) (dis : Disjoint A B)
    (left : (univ.filter (fun u => side u=false)).card ≤ A.card)
    (right : (univ.filter (fun u => side u=true)).card ≤ B.card) :
    ∃ e : U ↪ V, ∀ u, e u ∈ cond (side u) B A := by
  classical
  let L := univ.filter (fun u => side u=false)
  let R := univ.filter (fun u => side u=true)
  have lh : Fintype.card L ≤ Fintype.card A := by simpa only [Fintype.card_coe] using left
  have rh : Fintype.card R ≤ Fintype.card B := by simpa only [Fintype.card_coe] using right
  obtain ⟨le⟩ := Function.Embedding.nonempty_of_card_le lh
  obtain ⟨re⟩ := Function.Embedding.nonempty_of_card_le rh
  let f (u : U) : V := if h : side u=false then (le ⟨u,mem_filter.mpr ⟨mem_univ _,h⟩⟩).val
    else (re ⟨u,mem_filter.mpr ⟨mem_univ _,by cases z : side u <;> simp_all⟩⟩).val
  have lv (u : U) (hu : side u=false) : f u = (le ⟨u,mem_filter.mpr ⟨mem_univ _,hu⟩⟩).val :=
    by simp [f,hu]
  have rv (u : U) (hu : side u=true) : f u = (re ⟨u,mem_filter.mpr ⟨mem_univ _,hu⟩⟩).val :=
    by simp [f,hu]
  have loc (u : U) : f u ∈ cond (side u) B A := by
    cases h : side u
    · exact lv u h ▸ (le _).property
    · exact rv u h ▸ (re _).property
  have inj : Function.Injective f := by
    intro u v eq
    have same : side u=side v := by
      have l := loc u
      have r := loc v
      rw [←eq] at r
      cases h : side u <;> cases k : side v <;> simp only [h,k,Bool.cond_false,Bool.cond_true] at l r ⊢
      · exact False.elim (Finset.disjoint_left.mp dis l r)
      · exact False.elim (Finset.disjoint_left.mp dis r l)
    cases h : side v
    · rw [lv u (same.trans h),lv v h] at eq
      exact congrArg Subtype.val (le.injective (Subtype.ext eq))
    · rw [rv u (same.trans h),rv v h] at eq
      exact congrArg Subtype.val (re.injective (Subtype.ext eq))
  exact ⟨⟨f,inj⟩,loc⟩

/-- Fills each marked pair from the opposite shore and places both ends of
every additional crossing pair. All added vertices avoid both the marks
and the prescribed set. The sharp shore budgets also allow an extra mark
on a specified side. -/
theorem fill_marked_pairs {V : Type*} [Fintype V] (A B F : Finset V) (dis : Disjoint A B)
    (p d : ℕ) (e : Fin p × Bool ↪ V) (side : Fin p → Bool)
    (same : ∀ j b, e (j,b) ∈ cond (side j) B A)
    (left : p+(univ.filter (fun j => side j=false)).card+d+F.card≤A.card)
    (right : p+(univ.filter (fun j => side j=true)).card+d+F.card≤B.card) :
    ∃ z : (Fin p ⊕ (Fin d × Bool)) ↪ V,
      (∀ j, z (Sum.inl j) ∈ cond (side j) A B) ∧
      (∀ j b, z (Sum.inr (j,b)) ∈ cond b B A) ∧
      (∀ u, z u ∉ univ.map e ∧ z u ∉ F) := by
  classical
  let U := Fin p ⊕ (Fin d × Bool)
  let s : U → Bool := Sum.elim (fun j => !(side j)) Prod.snd
  let L := univ.filter (fun j => side j=false)
  let R := univ.filter (fun j => side j=true)
  have partition : L.card+R.card=p := by
    have comp : Lᶜ=R := by ext j;cases h : side j <;> simp [L,R,h]
    have z := card_add_card_compl L
    simpa [comp] using z
  let marks := univ.map e
  have marked (b : Bool) : (marks ∩ (cond b B A)).card =
      2*(univ.filter (fun j => side j=b)).card := by
    have eq : marks ∩ (cond b B A) = ((univ.filter (fun j => side j=b)) ×ˢ (univ : Finset Bool)).map e := by
      ext v
      simp only [marks,mem_inter,mem_map,mem_univ,true_and,mem_product,mem_filter,and_true]
      constructor
      · rintro ⟨⟨⟨j,t⟩,rfl⟩,where'⟩
        refine ⟨(j,t),?_,rfl⟩
        have loc := same j t
        cases h : side j <;> cases b <;> simp_all
        all_goals exact Finset.disjoint_left.mp dis (by assumption) (by assumption)
      · rintro ⟨⟨j,t⟩,h,rfl⟩
        exact ⟨⟨(j,t),rfl⟩,h ▸ same j t⟩
    rw [eq,card_map,card_product,card_univ,Fintype.card_bool,mul_comm]
  have need (b : Bool) : (univ.filter (fun u => s u=b)).card =
      (univ.filter (fun j => side j=(!b))).card+d := by
    rw [card_filter,card_filter,Fintype.sum_sum_type]
    cases b <;> simp [s,Fintype.sum_prod_type,add_comm]
  let avail (T : Finset V) := (T \ marks) \ F
  have room (b : Bool) : (univ.filter (fun u => s u=b)).card ≤ (avail (cond b B A)).card := by
    let T := cond b B A
    have m := marked b
    change (marks ∩ T).card = _ at m
    have fine := card_sdiff_add_card_inter T marks
    rw [inter_comm, m] at fine
    have f := card_le_card_sdiff_add_card (s:=T \ marks) (t:=F)
    rw [need]
    change _ ≤ (avail T).card
    change (T \ marks).card ≤ (avail T).card+F.card at f
    cases b <;> simp only [T,Bool.cond_false,Bool.cond_true,Bool.not_false,Bool.not_true] at *
    all_goals dsimp [L,R] at partition;omega
  have dl : Disjoint (avail A) (avail B) := dis.mono
    ((sdiff_subset).trans sdiff_subset) ((sdiff_subset).trans sdiff_subset)
  obtain ⟨z,loc⟩ := allocate_disjoint_shores s (avail A) (avail B) dl (room false) (room true)
  have safe (u : U) : z u ∈ avail (cond (s u) B A) := by cases h : s u <;> simpa [h] using loc u
  refine ⟨z,?_,?_,?_⟩
  · intro j
    have l := (mem_sdiff.mp (mem_sdiff.mp (safe (.inl j))).1).1
    cases h : side j <;> simpa [s,h] using l
  · intro j b
    exact (mem_sdiff.mp (mem_sdiff.mp (safe (.inr (j,b)))).1).1
  · intro u
    have h := mem_sdiff.mp (safe u)
    exact ⟨(mem_sdiff.mp h.1).2,h.2⟩

end Conformability
