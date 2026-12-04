import Conformability.OneCoreSurvivors

/-! Equality of the finite counts on the two equivalent presentations of an induced core. -/

namespace Conformability

open SimpleGraph Finset
open scoped Classical

theorem core_deficiency_instance_eq {V : Type*} (G : SimpleGraph V) (D : ℕ)
    {a b : Fintype V} {u v : DecidableRel G.Adj} :
    @deficiency V a G u D = @deficiency V b G v D := by
  cases Subsingleton.elim a b
  cases Subsingleton.elim u v
  rfl

theorem core_degree_instance_eq {V : Type*} (G : SimpleGraph V) (x : V)
    {a b : Fintype (G.neighborSet x)} : @SimpleGraph.degree V G x a = @SimpleGraph.degree V G x b := by
  cases Subsingleton.elim a b
  rfl

theorem core_walk_instance_eq {V : Type*} (G : SimpleGraph V) (ℓ : ℕ) (x y : V)
    {a b : DecidableEq V} {u v : LocallyFinite G} :
    (@SimpleGraph.finsetWalkLength V G a u ℓ x y).card = (@SimpleGraph.finsetWalkLength V G b v ℓ x y).card := by
  cases Subsingleton.elim a b
  cases Subsingleton.elim u v
  rfl

abbrev CoreHighType {X : Type*} (f : Fintype X) (H : SimpleGraph X) (r : DecidableRel H.Adj) (D : ℕ) :=
  ↥(@highCoreSet X f H r D)

noncomputable abbrev coreHighGraph {X : Type*} (f : Fintype X) (H : SimpleGraph X) (r : DecidableRel H.Adj) (D : ℕ) :=
  @afterStars X f H (@lowCoreVertices X f H r D)

/-- A walk-density inequality is independent of every finiteness and
decidability instance used to enumerate the survivor vertices and walks. -/
theorem core_residual_density_align {X : Type*} (H : SimpleGraph X) (D ℓ n : ℕ) (b : ℝ)
    {f f' : Fintype X} {r r' : DecidableRel H.Adj}
    {s : Fintype (CoreHighType f H r D)} {s' : Fintype (CoreHighType f' H r' D)}
    {d : DecidableEq (CoreHighType f H r D)} {d' : DecidableEq (CoreHighType f' H r' D)}
    {l : LocallyFinite (coreHighGraph f H r D)} {l' : LocallyFinite (coreHighGraph f' H r' D)} :
    (∀ x y, b*(@Fintype.card _ s:ℝ)^n ≤
      ((@SimpleGraph.finsetWalkLength _ (coreHighGraph f H r D) d l ℓ x y).card:ℝ)) →
    (∀ x y, b*(@Fintype.card _ s':ℝ)^n ≤
      ((@SimpleGraph.finsetWalkLength _ (coreHighGraph f' H r' D) d' l' ℓ x y).card:ℝ)) := by
  cases Subsingleton.elim f f'
  cases Subsingleton.elim r r'
  cases Subsingleton.elim s s'
  cases Subsingleton.elim d d'
  cases Subsingleton.elim l l'
  exact id

end Conformability
