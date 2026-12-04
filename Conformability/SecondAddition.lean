import Conformability.BlockedCut
import Conformability.ChenFu
import Conformability.Maximal
import Conformability.SmallDeficiency

/-! Obstructions created by a second edge addition in Section 2.3, Step 2. -/

open Finset SimpleGraph
open scoped Classical

namespace Conformability

variable {V W : Type*}

/-- In a genuinely new copy, some ordered edge maps to the ordered pair of added endpoints. -/
private theorem new_copy_uses_edge {F : SimpleGraph V} {H : SimpleGraph W} {x y : V}
    (f : W ↪ V) (he : ∀ ⦃a b⦄, H.Adj a b → (F ⊔ edge x y).Adj (f a) (f b))
    (hold : ¬ Occurs H F) : ∃ p q, H.Adj p q ∧ f p = x ∧ f q = y := by
  by_contra! h
  apply hold
  refine ⟨f, fun {a b} hab => ?_⟩
  rcases he hab with hbase | hadded
  · exact hbase
  · rcases ((edge_adj _ _ _ _).mp hadded).1 with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact (h a b hab h₁ h₂).elim
    · exact (h b a hab.symm h₂ h₁).elim

/-- A nonconformable obstruction uses the new edge and has deficiency at most `D-3`. -/
def NewNonconformableCopy (F : SimpleGraph V) (x y : V) (D : ℕ) : Prop :=
  ∃ (m : ℕ) (H : SimpleGraph (Fin m)) (f : Fin m ↪ V) (p q : Fin m),
    (∀ ⦃a b⦄, H.Adj a b → (F ⊔ edge x y).Adj (f a) (f b)) ∧
      H.Adj p q ∧ f p = x ∧ f q = y ∧ H.maxDegree = D ∧
      ¬ Conformable H D ∧ deficiency H D + 3 ≤ D

private def NewSubdivision (F : SimpleGraph V) (x y : V) (D : ℕ) : Prop :=
  ∃ (a b : Fin (D + 1)) (f : Option (Fin (D + 1)) ↪ V) (p q : Option (Fin (D + 1))),
    a ≠ b ∧ (∀ ⦃s t⦄, (subdividedClique a b).Adj s t → (F ⊔ edge x y).Adj (f s) (f t)) ∧
      (subdividedClique a b).Adj p q ∧ f p = x ∧ f q = y

private theorem obstruction_alternatives [Fintype V] (F : SimpleGraph V) {D : ℕ}
    (adm : Admissible F D) (hD : 3 ≤ D) (hn : Fintype.card V ≤ 2 * D - 1) {x y : V}
    (bad : ¬ Admissible (F ⊔ edge x y) D) :
    NewNonconformableCopy F x y D ∨ NewSubdivision F x y D := by
  classical
  unfold Admissible at bad
  rcases not_and_or.mp bad with h | h
  · left
    push Not at h
    obtain ⟨m, H, dr, ⟨f, he⟩, hmax, hbad⟩ := h
    cases Subsingleton.elim dr (fun a b => Classical.propDecidable (H.Adj a b))
    have hold : ¬ Occurs H F := fun present => hbad (adm.1 m H present hmax)
    obtain ⟨p, q, hpq, hp, hq⟩ := new_copy_uses_edge f he hold
    have hcard := Fintype.card_le_of_injective f f.injective
    have hsmall := small_deficiency_of_not_conformable H hmax hD (hcard.trans hn) hbad
    exact ⟨m, H, f, p, q, he, hpq, hp, hq, hmax, hbad, by omega⟩
  · right
    push Not at h
    obtain ⟨even, a, b, hab, ⟨f, he⟩⟩ := h
    obtain ⟨p, q, hpq, hp, hq⟩ := new_copy_uses_edge f he (adm.2 even a b hab)
    exact ⟨a, b, f, p, q, hab, he, hpq, hp, hq⟩

private theorem subdivision_none_degree {D : ℕ} {a b : Fin (D + 1)} (hab : a ≠ b) :
    (subdividedClique a b).degree none = 2 := by
  have h : (subdividedClique a b).neighborFinset none = {some a, some b} := by
    ext z
    rw [SimpleGraph.mem_neighborFinset]
    cases z <;> simp [subdividedClique]
  rw [← card_neighborFinset_eq_degree, h]
  simp [hab]

private theorem subdivision_deficiency {D : ℕ} {a b : Fin (D + 1)} (hab : a ≠ b) :
    deficiency (subdividedClique a b) D = D - 2 := by
  rw [deficiency, Fintype.sum_option, subdivision_none_degree hab]
  simp [subdividedClique_degree hab]

/-- Every obstruction made by an added edge crossing a small cut forces at least
one pre-existing crossing neighbor at the endpoint in the small shore. -/
private theorem blocked_edge_had_neighbor [Fintype V] (F : SimpleGraph V) {D : ℕ}
    (adm : Admissible F D) (hD : 3 ≤ D) (hn : Fintype.card V ≤ 2 * D - 1)
    (U : Finset V) {x y : V} (hx : x ∈ U) (hy : y ∉ U)
    (size : U.card + 2 ≤ D) (cut : edgeCutSize F U + 3 ≤ D)
    (bad : ¬ Admissible (F ⊔ edge x y) D) : 1 ≤ (F.neighborFinset x \ U).card := by
  rcases obstruction_alternatives F adm hD hn bad with h | h
  · obtain ⟨m, H, f, p, q, he, _, hp, _, hmax, _, hsmall⟩ := h
    have hd (w) : H.degree w ≤ D := hmax ▸ H.degree_le_maxDegree w
    have hone : D - H.degree p ≤ deficiency H D :=
      single_le_sum (f := fun z => D - H.degree z) (fun _ _ => Nat.zero_le _) (mem_univ p)
    have hout := (blocked_cross_edge F U H f hx hy he hd (by omega) size cut p hp).2
    omega
  · obtain ⟨a, b, f, p, q, hab, he, _, hp, _⟩ := h
    have hd (w : Option (Fin (D + 1))) :
        2 ≤ (subdividedClique a b).degree w ∧ (subdividedClique a b).degree w ≤ D := by
      cases w with
      | none => rw [subdivision_none_degree hab]; omega
      | some i => rw [subdividedClique_degree hab i]; omega
    have hsmall := subdivision_deficiency hab
    have hout := (blocked_cross_edge F U _ f hx hy he (fun w => (hd w).2)
      (by omega) size cut p hp).2
    have := (hd p).1
    omega

private theorem new_subdivision_impossible [Fintype V] (G : SimpleGraph V) {D : ℕ}
    (hD : 5 ≤ D) (hn : Fintype.card V + 1 = 2 * D) (cap : ∀ z, G.degree z ≤ D)
    (adm : Admissible G D)
    (maximal : ∀ x y, x ≠ y → ¬ G.Adj x y → G.degree x < D → G.degree y < D →
      ¬ Admissible (G ⊔ edge x y) D)
    {u v : V} (huv : u ≠ v) (hu : G.degree u < D) (hv : G.degree v < D) :
    ¬ NewSubdivision G u v D := by
  rintro ⟨a, b, f, p, q, hab, he, hpq, hp, hq⟩
  let e : Fin (D + 1) ↪ V := ⟨fun i => f (some i), fun _ _ h => Option.some.inj (f.injective h)⟩
  let S := univ.map e
  let U := Sᶜ
  have orig (i : Fin (D + 1)) : f (some i) ∈ S := mem_map.mpr ⟨i, mem_univ _, rfl⟩
  have hcard : S.card = D + 1 := by simp [S]
  have hUcard : U.card + 2 = D := by
    have h := card_compl_add_card S
    change Sᶜ.card + 2 = D
    omega
  have hcap := bounded_after_addition G cap huv hu hv
  have full (i : Fin (D + 1)) : ((subdividedClique a b).neighborFinset (some i)).map f =
      (G ⊔ edge u v).neighborFinset (f (some i)) := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨t, ht, rfl⟩ := mem_map.mp hz
      exact (mem_neighborFinset _ _ _).mpr (he ((mem_neighborFinset _ _ _).mp ht))
    · rw [card_map, card_neighborFinset_eq_degree, card_neighborFinset_eq_degree,
        subdividedClique_degree hab]
      exact hcap _
  have crosses (z : V) (hz : z ∈ U) (t : V) (ht : t ∈ G.neighborFinset z \ U) :
      z = f none ∧ (t = f (some a) ∨ t = f (some b)) := by
    obtain ⟨hzt, htU⟩ := mem_sdiff.mp ht
    have htS : t ∈ S := by simpa [U] using htU
    obtain ⟨i, _, rfl⟩ := mem_map.mp htS
    have adj := ((G.mem_neighborFinset _ _).mp hzt).symm
    have hz' : z ∈ (G ⊔ edge u v).neighborFinset (f (some i)) :=
      (mem_neighborFinset _ _ _).mpr (Or.inl adj)
    rw [← full] at hz'
    obtain ⟨k, hk, hkz⟩ := mem_map.mp hz'
    cases k with
    | none =>
      have ha : i = a ∨ i = b := (mem_neighborFinset _ _ _).mp hk
      refine ⟨hkz.symm, ?_⟩
      rcases ha with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    | some j =>
      exact (mem_compl.mp hz (hkz ▸ orig j)).elim
  have rowBound (z : V) (hz : z ∈ U) : (G.neighborFinset z \ U).card ≤
      if z = f none then 2 else 0 := by
    split_ifs with h
    · apply (card_le_card (t := {f (some a), f (some b)}) ?_).trans card_le_two
      intro t ht
      simpa only [mem_insert, mem_singleton] using (crosses z hz t ht).2
    · have hzero : G.neighborFinset z \ U = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun t ht => h (crosses z hz t ht).1
      simp [hzero]
  have hcut : edgeCutSize G U ≤ 2 := by
    calc
      _ ≤ _ := sum_le_sum rowBound
      _ ≤ 2 := by by_cases h : f none ∈ U <;> simp [h]
  obtain ⟨x, hx, hxother⟩ := exists_mem_ne (s := U) (by omega) (f none)
  have empty : G.neighborFinset x \ U = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun t ht => hxother (crosses x hx t ht).1
  have small : G.degree x < D := by
    have sub : G.neighborFinset x ⊆ U := sdiff_eq_empty_iff_subset.mp empty
    have card := card_le_card sub
    rw [G.card_neighborFinset_eq_degree] at card
    omega
  have chooseEnd : ∃ y, y ∈ S ∧ G.degree y < D := by
    cases p with
    | some i => exact ⟨u, hp ▸ orig i, hu⟩
    | none =>
      cases q with
      | some j => exact ⟨v, hq ▸ orig j, hv⟩
      | none => exact False.elim hpq
  obtain ⟨y, hyS, hydef⟩ := chooseEnd
  have hy : y ∉ U := fun h => mem_compl.mp h hyS
  have missing : ¬ G.Adj x y := by
    intro ha
    have hm := mem_sdiff.mpr ⟨(G.mem_neighborFinset x y).mpr ha, hy⟩
    simp [empty] at hm
  have bad := maximal x y (fun h => hy (h ▸ hx)) missing small hydef
  have need := blocked_edge_had_neighbor G adm (by omega) (by omega) U hx hy
    (by omega) (by omega) bad
  simp [empty] at need

/-- A degree-preserving edge addition to the maximal graph cannot create the
subdivided-clique obstruction of Chen and Fu. -/
theorem added_edge_excludes_subdivided_clique [Fintype V] (G : SimpleGraph V) {D : ℕ}
    (hD : 5 ≤ D) (hn : Fintype.card V + 1 = 2 * D) (cap : ∀ z, G.degree z ≤ D)
    (adm : Admissible G D)
    (maximal : ∀ x y, x ≠ y → ¬ G.Adj x y → G.degree x < D → G.degree y < D →
      ¬ Admissible (G ⊔ edge x y) D)
    {u v : V} (huv : u ≠ v) (hu : G.degree u < D) (hv : G.degree v < D)
    (even : Even D) {a b : Fin (D + 1)} (hab : a ≠ b) :
    ¬ Occurs (subdividedClique a b) (G ⊔ edge u v) := by
  rintro ⟨f, he⟩
  obtain ⟨p, q, hpq, hp, hq⟩ := new_copy_uses_edge f he (adm.2 even a b hab)
  exact new_subdivision_impossible G hD hn cap adm maximal huv hu hv
    ⟨a, b, f, p, q, hab, he, hpq, hp, hq⟩

/-- In an edge-maximal admissible graph at the padded order, each eligible addition
creates a nonconformable obstruction which uses the added edge. -/
theorem new_nonconformable_of_maximal [Fintype V] (G : SimpleGraph V) {D : ℕ}
    (hD : 5 ≤ D) (hn : Fintype.card V + 1 = 2 * D) (cap : ∀ z, G.degree z ≤ D)
    (adm : Admissible G D)
    (maximal : ∀ x y, x ≠ y → ¬ G.Adj x y → G.degree x < D → G.degree y < D →
      ¬ Admissible (G ⊔ edge x y) D)
    {u v : V} (huv : u ≠ v) (hnon : ¬ G.Adj u v) (hu : G.degree u < D) (hv : G.degree v < D) :
    NewNonconformableCopy G u v D := by
  exact (obstruction_alternatives G adm (by omega) (by omega) (maximal u v huv hnon hu hv)).resolve_right
    (new_subdivision_impossible G hD hn cap adm maximal huv hu hv)

/-- Deficiency is invariant under relabeling the vertices. -/
private theorem deficiency_of_iso [Fintype V] [Fintype W]
    {H : SimpleGraph W} {J : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel J.Adj]
    (e : H ≃g J) (D : ℕ) :
    deficiency H D = deficiency J D := by
  unfold deficiency
  exact Fintype.sum_equiv e.toEquiv _ _ fun w => by rw [← e.degree_eq w]; rfl

/-- Step 2 of Section 2.3. A missing edge between deficient vertices of an
edge-maximal admissible graph gives an induced subgraph of order at least
`(3D+1)/2` and deficiency strictly below `D`. -/
theorem large_induced_core_of_missing_deficient_edge [Fintype V] (G : SimpleGraph V) {D : ℕ}
    (hD : 5 ≤ D) (hn : Fintype.card V + 1 = 2 * D) (cap : ∀ z, G.degree z ≤ D)
    (adm : Admissible G D)
    (maximal : ∀ x y, x ≠ y → ¬ G.Adj x y → G.degree x < D → G.degree y < D →
      ¬ Admissible (G ⊔ edge x y) D)
    {u v : V} (huv : u ≠ v) (hnon : ¬ G.Adj u v) (hu : G.degree u < D) (hv : G.degree v < D) :
    ∃ S : Finset V, u ∈ S ∧ v ∈ S ∧ 3 * D + 1 ≤ 2 * S.card ∧
      deficiency (G.induce (S : Set V)) D < D := by
  obtain ⟨m, H, f, p, q, he, hpq, hp, hq, hmax, _, hsmall⟩ :=
    new_nonconformable_of_maximal G hD hn cap adm maximal huv hnon hu hv
  let S := univ.map f
  have mem (i : Fin m) : f i ∈ S := mem_map.mpr ⟨i, mem_univ _, rfl⟩
  have huS : u ∈ S := hp ▸ mem p
  have hvS : v ∈ S := hq ▸ mem q
  let J := G.comap f
  have missing : ¬ J.Adj p q := by
    change ¬ G.Adj (f p) (f q)
    simpa [hp, hq] using hnon
  have sub : H ≤ J ⊔ edge p q := by
    intro i j hij
    rcases he hij with old | added
    · exact Or.inl old
    · apply Or.inr
      refine (edge_adj _ _ _ _).mpr ⟨?_, hij.ne⟩
      rcases ((edge_adj _ _ _ _).mp added).1 with ⟨hi, hj⟩ | ⟨hi, hj⟩
      · exact Or.inl ⟨f.injective (hi.trans hp.symm), f.injective (hj.trans hq.symm)⟩
      · exact Or.inr ⟨f.injective (hi.trans hq.symm), f.injective (hj.trans hp.symm)⟩
  let copy : (J ⊔ edge p q).Copy (G ⊔ edge u v) :=
    ⟨⟨f, fun {i j} hadj => by
      rcases hadj with old | added
      · exact Or.inl old
      · apply Or.inr
        rcases ((edge_adj _ _ _ _).mp added).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (edge_adj _ _ _ _).mpr ⟨Or.inl ⟨hp, hq⟩, f.injective.ne hpq.ne⟩
        · exact (edge_adj _ _ _ _).mpr ⟨Or.inr ⟨hq, hp⟩, f.injective.ne hpq.ne.symm⟩⟩, f.injective⟩
  have localCap (i : Fin m) : (J ⊔ edge p q).degree i ≤ D :=
    (copy.degree_le i).trans (bounded_after_addition G cap huv hu hv (f i))
  have small := deficiency_before_blocked_edge J H hpq.ne missing localCap sub hsmall
  let e : Fin m ≃ (S : Set V) := Equiv.ofBijective (fun w => ⟨f w, mem w⟩)
    ⟨fun _ _ h => f.injective (congrArg Subtype.val h), by
      rintro ⟨z, hz⟩
      obtain ⟨i, _, rfl⟩ := mem_map.mp hz
      exact ⟨i, rfl⟩⟩
  let iso : J ≃g G.induce (S : Set V) := ⟨e, Iff.rfl⟩
  have hdef : deficiency (G.induce (S : Set V)) D < D := by
    rw [← deficiency_of_iso iso]
    exact small
  have hsize : Sᶜ.card + 2 ≤ D := by
    have : Nonempty (Fin m) := ⟨p⟩
    have hcard := H.maxDegree_lt_card_verts
    rw [hmax, Fintype.card_fin] at hcard
    have hS : S.card = m := by simp [S]
    have := card_compl_add_card S
    omega
  have hcut := cut_add_two_le_induced_deficiency G S cap huS hvS huv hu hv
  have create (x : V) (hx : x ∈ Sᶜ) (y : V) (hy : y ∉ Sᶜ)
      (dx : G.degree x < D) (dy : G.degree y < D) (hnxy : ¬ G.Adj x y) :
      HasSmallDeficiencyCopyThrough (G ⊔ edge x y) x D 3 := by
    obtain ⟨m', H', f', p', q', he', _, hp', _, hmax', _, hdef'⟩ :=
      new_nonconformable_of_maximal G hD hn cap adm maximal (u := x) (v := y)
        (fun h => hy (h ▸ hx)) hnxy dx dy
    exact ⟨m', H', f', p', hp', he', fun z => hmax' ▸ H'.degree_le_maxDegree z, hdef'⟩
  have order := (blocked_shore_order G Sᶜ (by simpa using huS) (by simpa using hvS)
    huv hu hv hsize (by omega) create).2.2 hn
  exact ⟨S, huS, hvS, by simpa using order, hdef⟩

end Conformability
