import Conformability.OrdinaryCrossingTree
import Conformability.ProtectedCoreCrossings
import Conformability.MarkedCrossingScale

namespace Conformability.CrossingSelection
open SimpleGraph Finset
open scoped Classical

/-- Cases (1) and (2) of the physical path assignment. The initial even
palettes can come from either boundary preparation. The high stars and
their palettes are the ones that preparation actually colored. -/
theorem original_ordinary_crossings (k : ℕ) (large : 10000≤k) :
    ∃ N : ℕ, ∀ {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
      {D : ℕ}, N≤D → (∀ v, G.degree v≤D) → Fintype.card V+1≤2*D → deficiency G D<D →
      ∀ (A B U Z : Finset V) (a : ℕ), Disjoint A B → Disjoint A U → Disjoint B U →
      A∪B∪U=univ → Z⊆U → U.card≤a → Z.card≤k → 100*a≤D/(k*k) →
      D≤A.card+a → D≤B.card+a →
      (∀ v∈A, D≤(G.neighborFinset v∩A).card+a) → (∀ v∈B, D≤(G.neighborFinset v∩B).card+a) →
      (∀ v∉Z, D-G.degree v≤D/k) → (∀ v∈Z, D/(k*k)/2≤D-G.degree v) →
      ∀ P : V → Finset (Fin (D+1)), (∀ v∉Z, (P v)ᶜ.card≤1+D/k+Z.card) →
      (∀ i, (univ.filter (fun v => v∉Z ∧ i∉P v)).card≤10+Z.card) →
      ∃ (A' B' T : Finset V), A⊆A' ∧ B⊆B' ∧ T⊆U ∧ Disjoint A' B' ∧
        Disjoint A' (Z∪T) ∧ Disjoint B' (Z∪T) ∧ A'∪B'∪(Z∪T)=univ ∧
        Nonempty (PhysicalCrossingTree G A' B' Z D P) := by
  classical
  obtain ⟨N,scale⟩ := marked_path_scale k large
  refine ⟨max N 2700,?_⟩
  intro V _ G _ D big cap order budget A B U Z a ab au bu cover zu us zs small
    aSize bSize left right low high P row col
  let t := D/(k*k)
  let ℓ := t/2
  have huge : 2700≤D := (le_max_right ..).trans big
  obtain ⟨gap,supply,move,rate,rows,_,step⟩ := scale D ((le_max_left ..).trans big) a small
  obtain ⟨A',B',T,aa,bb,tu,ab',az,bz,zt,part,loadA,loadB,centers⟩ := enlarge_small_deficiency_cores D a t (D/k) A B U Z
    ab au bu zu cover us cap (fun v hv => by have := low v (mem_sdiff.mp hv).2;omega) move left right
  have YT : T⊆Z∪T := subset_union_right
  have ca := card_le_card aa
  have cb := card_le_card bb
  have leftRoom (v) (hv : v∈T) : ℓ≤(G.neighborFinset v∩A').card :=
    ((by dsimp [ℓ];omega : ℓ≤t).trans (centers v hv).1).trans
      (card_le_card (fun _ hw => mem_inter.mpr ⟨(mem_inter.mp hw).1,aa (mem_inter.mp hw).2⟩))
  have rightRoom (v) (hv : v∈T) : ℓ≤(G.neighborFinset v∩B').card :=
    ((by dsimp [ℓ];omega : ℓ≤t).trans (centers v hv).2).trans
      (card_le_card (fun _ hw => mem_inter.mpr ⟨(mem_inter.mp hw).1,bb (mem_inter.mp hw).2⟩))
  obtain ⟨F,L,R,middle,oldAway,load⟩ := protected_small_deficiency_crossings cap order A' B' (Z∪T) T
    ab' az bz part (by omega) (by omega) budget YT
    (fun v hv => high _ ((mem_union.mp (mem_sdiff.mp hv).1).resolve_right (mem_sdiff.mp hv).2)) supply
    leftRoom rightRoom loadA loadB (by change ℓ≤a+t;dsimp [ℓ];omega)
  have oldClean (j v) (hv : (F.path j).Touches v) : v∉Z := by
    rcases mem_union.mp (oldAway j v hv) with a'|vt
    · rcases mem_union.mp a' with ha|hb
      · exact fun hz => Finset.disjoint_left.mp az ha (mem_union_left _ hz)
      · exact fun hz => Finset.disjoint_left.mp bz hb (mem_union_left _ hz)
    · exact fun hz => Finset.disjoint_left.mp zt hz vt
  have bd : t*(k*k)≤D := Nat.div_mul_le_self ..
  have ak : a≤t := by change 100*a≤t at small;omega
  have loss : 18*(10+k)*(a+t)≤D := by
    have mul := Nat.mul_le_mul (show 10+k≤2*k by omega) (show a+t≤2*t by omega)
    have strong := Nat.mul_le_mul_right (k*t) (show 72≤k by omega)
    nlinarith
  exact ⟨A',B',T,aa,bb,tu,ab',az,bz,part,physical_tree_of_ordinary_crossings F L R oldClean P (a+t)
    (1+D/k+k) (10+k) (by omega) (by omega) load rate rows loss
    (fun i => (col i).trans (by omega)) (fun v hv => (row v hv).trans (by omega))⟩
end Conformability.CrossingSelection
