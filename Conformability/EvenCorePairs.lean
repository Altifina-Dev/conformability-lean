import Conformability.Pairs
import Conformability.ColorInterpolation

/-! Independent pairs from an arbitrary conformable even core, Lemma 5.3. -/

namespace Conformability

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {D : ℕ}

/-- In every proper coloring the complement contains all pairs obtained by pairing
vertices within each class, leaving one vertex for each odd class. -/
theorem class_pair_matching (c : G.Coloring (Fin (D+1))) :
    HasMatchingOfSize Gᶜ (∑ i, colorClassSize (fun v => c v) i / 2) := by
  classical
  let n (i : Fin (D+1)) := colorClassSize (fun v => c v) i
  let A (i : Fin (D+1)) := {v // c v = i}
  have size (i : Fin (D+1)) : Fintype.card (A i) = n i := by
    change Fintype.card {v // c v = i} = _
    rw [Fintype.card_subtype]
    rfl
  let e (i : Fin (D+1)) : Fin (n i) ≃ A i := Fintype.equivOfCardEq (by simp [size])
  let T := (i : Fin (D+1)) × Fin (n i / 2)
  let idx : Fin (∑ i, n i / 2) ≃ T := Fintype.equivOfCardEq (by simp [T,Fintype.card_sigma])
  let slot (i : Fin (D+1)) (j : Fin (n i / 2)) (b : Bool) : Fin (n i) :=
    ⟨2*j.val + (if b then 1 else 0),by have := j.isLt; cases b <;> simp <;> omega⟩
  let vertex (p : Fin (∑ i, n i / 2) × Bool) :=
    (e (idx p.1).1 (slot (idx p.1).1 (idx p.1).2 p.2)).val
  have color (a b) : c (vertex (a,b)) = (idx a).1 :=
    (e _ (slot _ _ _)).property
  have inj (s t : T) (b d : Bool) (eq :
      (e s.1 (slot s.1 s.2 b)).val = (e t.1 (slot t.1 t.2 d)).val) : s = t ∧ b = d := by
    obtain ⟨i,j⟩ := s
    obtain ⟨i',j'⟩ := t
    have ii : i = i' := (e i (slot i j b)).property.symm.trans
      ((congrArg (fun v => c v) eq).trans (e i' (slot i' j' d)).property)
    subst i'
    have same := congrArg Fin.val ((e i).injective (Subtype.ext eq))
    cases b <;> cases d <;> simp [slot] at same ⊢
    all_goals first | omega | exact congrArg (Sigma.mk i) (Fin.ext (by omega))
  let f : (Fin (∑ i, n i / 2) × Bool) ↪ V := ⟨vertex,by
    rintro ⟨a,b⟩ ⟨a',b'⟩ he
    obtain ⟨isa,bs⟩ := inj (idx a) (idx a') b b' he
    exact Prod.ext (idx.injective isa) bs⟩
  refine ⟨f,fun i => (G.compl_adj _ _).mpr ⟨?_,?_⟩⟩
  · intro eq
    have := congrArg Prod.snd (f.injective eq)
    cases this
  · intro adj
    exact c.valid adj ((color i false).trans (color i true).symm)

/-- Conformability in the even-core deficiency range gives a coloring by independent
pairs, singleton classes in bijection with the deficiencies, and unused colors. -/
theorem even_core_pair_classes (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : ℕ) (conf : Conformable G D) (order : Even (Fintype.card V))
    (cap : ∀ v, G.degree v ≤ D)
    (room : Fintype.card V + deficiency G D ≤ 2*(D+1))
    (small : deficiency G D ≤ Fintype.card V) :
    ∃ c : G.Coloring (Fin (D+1)),
      classesOfSize c 1 = deficiency G D ∧
      classesOfSize c 2 = (Fintype.card V-deficiency G D)/2 ∧
      classesOfSize c 0 = D+1-(Fintype.card V+deficiency G D)/2 ∧
      ∀ i, colorClassSize (fun v => c v) i ≤ 2 := by
  classical
  obtain ⟨a,ha⟩ := conf
  let n (i : Fin (D+1)) := colorClassSize (fun v => a v) i
  let M := ∑ i, n i / 2
  let S := ∑ i, n i % 2
  have nsum : 2*M + S = Fintype.card V := by
    change 2*(∑ i, n i / 2) + ∑ i, n i % 2 = _
    rw [mul_sum,← sum_add_distrib,← sum_colorClassSize (fun v => a v)]
    exact sum_congr rfl fun i _ => by change 2*(n i / 2) + n i % 2 = n i; omega
  have evenN : Fintype.card V % 2 = 0 := Nat.even_iff.mp order
  have count : oppositeParityCount (fun v => a v) = S := by
    unfold oppositeParityCount
    rw [card_filter]
    apply sum_congr rfl
    intro i _
    change (if n i % 2 ≠ Fintype.card V % 2 then 1 else 0) = n i % 2
    rw [evenN]
    split <;> omega
  have sdef : S ≤ deficiency G D := count ▸ ha
  have mod := oppositeParityCount_mod_two G cap (fun v => a v)
  rw [count] at mod
  let m := (Fintype.card V - deficiency G D)/2
  have eqm : 2*m + deficiency G D = Fintype.card V := by dsimp [m]; omega
  have enough : m ≤ M := by omega
  obtain ⟨e,good⟩ := class_pair_matching a
  let select (i : Fin m) : Fin M := ⟨i.val,lt_of_lt_of_le i.isLt enough⟩
  let pair : Fin m × Bool ↪ V := ⟨fun p => e (select p.1,p.2),by
    rintro ⟨i,b⟩ ⟨j,d⟩ h
    have eq := e.injective h
    exact Prod.ext (Fin.ext (congrArg (fun p : Fin M × Bool => p.1.val) eq))
      (congrArg (fun p : Fin M × Bool => p.2) eq)⟩
  have matchSize : HasMatchingOfSize Gᶜ m := ⟨pair,fun i => good (select i)⟩
  obtain ⟨c,pairs,ones,empty,bounds⟩ :=
    coloringOfIndependentPairs G (k := D+1) matchSize (by omega)
  exact ⟨c,by omega,pairs,by omega,bounds⟩

end Conformability
