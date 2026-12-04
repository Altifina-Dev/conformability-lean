import Conformability.ExteriorGroupChoice
import Conformability.OddCorePreparation

namespace Conformability

open SimpleGraph Finset
open scoped Classical

variable {V X I : Type*} [Fintype V] [Fintype X] [Fintype I] {q : ℕ}

/-- The group data for the small-exterior case. Singletons count only inner
vertices. Each pair can be extended by one exterior vertex. -/
structure SmallExteriorGroups (G : SimpleGraph (V ⊕ X)) (Z : Finset V) (allow : V → I → Prop) where
  group : G.Coloring (Fin q)
  single : I ↪ Fin q
  singleton : ∀ i, ∃! v : V, group (.inl v) = single i
  permitted : ∀ v i, group (.inl v) = single i → v ∉ Z ∧ allow v i
  pairs : ∀ k ∉ Set.range single, ∃ v w : V, v ≠ w ∧ group (.inl v) = k ∧ group (.inl w) = k ∧
    ∀ x : V, group (.inl x) = k → x = v ∨ x = w
  exterior : ∀ x i, group (.inr x) ≠ single i
  oneHigh : ∀ k, ((Z.disjSum (univ : Finset X)).filter (fun v => group v = k)).card ≤ 1
  twoLow : ∀ k, ((Z.disjSum (univ : Finset X))ᶜ.filter (fun v => group v = k)).card ≤ 2

/-- Construct the groups, attach each exterior vertex to a low pair, and
retain all singleton prescriptions. -/
theorem small_exterior_groups (G : SimpleGraph (V ⊕ X)) (Z : Finset V) (allow : V → I → Prop)
    (m : ℕ) (sizeV : Fintype.card V = q+m) (sizeI : Fintype.card I+m = q)
    (deg : V → ℕ) (neighbors : ∀ v, m+deg v ≤ (shoreGraph G)ᶜ.degree v)
    (high : ∀ v ∈ Z, q+Z.card ≤ m+deg v)
    (blocked : ∀ v ∉ Z, (univ.filter (fun i => ¬allow v i)).card ≤ deg v)
    (scarce : ∀ i, (univ.filter (fun v => ¬allow v i)).card + Z.card ≤ m)
    (attach : ∀ x : X, Fintype.card I+Z.card+(univ.filter (fun v : V => G.Adj (.inl v) (.inr x))).card+
      Fintype.card X ≤ q) : Nonempty (SmallExteriorGroups (q := q) G Z allow) := by
  classical
  obtain ⟨j,hj⟩ := boundary_group_matching (shoreGraph G) Z allow q m sizeV sizeI deg neighbors high blocked scarce
  obtain ⟨g,s,one,ok,two,diff⟩ := boundary_group_slots j hj
  let N (x : X) := univ.filter (fun v : V => G.Adj (.inl v) (.inr x))
  obtain ⟨f,hf⟩ := exterior_group_choice g s Z N attach
  let col := Sum.elim g f
  have good {a b : V ⊕ X} (ab : G.Adj a b) : col a ≠ col b := by
    rcases a with v|x <;> rcases b with w|y
    · exact fun eq => (diff v w (fun e => ab.ne (congrArg Sum.inl e)) eq).1 ab
    · exact (hf y).2.2 v (mem_filter.mpr ⟨mem_univ _,ab⟩)
    · exact ((hf x).2.2 w (mem_filter.mpr ⟨mem_univ _,ab.symm⟩)).symm
    · exact fun eq => ab.ne (congrArg Sum.inr (f.injective eq))
  let p := Coloring.mk (G := G) col good
  refine ⟨⟨p,s,one,ok,two,fun x i eq => (hf x).1 ⟨i,eq.symm⟩,?_,?_⟩⟩
  · intro k
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨za,ca⟩ := mem_filter.mp ha
    obtain ⟨zb,cb⟩ := mem_filter.mp hb
    have eq := ca.trans cb.symm
    rcases a with v|x <;> rcases b with w|y
    · have vz : v ∈ Z := by simpa using za
      have wz : w ∈ Z := by simpa using zb
      by_cases e : v = w
      · exact congrArg Sum.inl e
      · exact False.elim ((diff v w e eq).2 ⟨vz,wz⟩)
    · exact False.elim ((hf y).2.1 v (by simpa using za) eq)
    · exact False.elim ((hf x).2.1 w (by simpa using zb) eq.symm)
    · exact congrArg Sum.inr (f.injective eq)
  · intro k
    let A := (Z.disjSum (univ : Finset X))ᶜ.filter (fun v => p v = k)
    by_cases single : k ∈ Set.range s
    · obtain ⟨i,rfl⟩ := single
      obtain ⟨w,_,only⟩ := one i
      have sub : A ⊆ {Sum.inl w} := by
        intro a ha
        obtain ⟨lo,ca⟩ := mem_filter.mp ha
        rcases a with v|x
        · exact mem_singleton.mpr (congrArg Sum.inl (only v ca))
        · simp at lo
      exact (card_le_card sub).trans (by simp)
    · obtain ⟨v,w,_,_,_,only⟩ := two k single
      have sub : A ⊆ {Sum.inl v, Sum.inl w} := by
        intro a ha
        obtain ⟨lo,ca⟩ := mem_filter.mp ha
        rcases a with u|x
        · rcases only u ca with rfl | rfl <;> simp
        · simp at lo
      exact (card_le_card sub).trans (card_le_two ..)

end Conformability
