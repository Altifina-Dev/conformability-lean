import Conformability.PhysicalCrossingTree
import Conformability.MarkedCrossingSeparator
import Conformability.ProtectedCoreCrossings
import Conformability.ExpandedCoreGeometry
import Conformability.MarkedStarPalettes

namespace Conformability.CrossingSelection
open SimpleGraph Finset
open scoped Classical
open private cls sz from Conformability.SeparatorSwap

set_option maxHeartbeats 1500000 in
/-- The marked-path stage in the odd, small-deficiency case, starting
from the two original cores, an extremal coloring, and its legal boundary
omissions. The palette and the star coloring in the conclusion are the
same ones on which the constructed physical paths reserve their labels. -/
theorem small_deficiency_marked_paths (u : ℕ) :
    ∃ ε : ℝ, 0<ε ∧ ∃ N : ℕ, ∀ {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
      {D : ℕ} {Y : Finset V} (c : G.Coloring (Fin (D+1))) (O : V → Finset (Fin (D+1))),
      ExtremalSaturated Y c → LegalOmissions c O → (∀ v∈Y, G.degree v<D) →
      (2≤Y.card ∨ ∀ v, G.degree v<D → v∈Y) →
      N≤D → (∀ v, G.degree v≤D) → Fintype.card V+1≤2*D →
      D+1+deficiency G D≤Fintype.card V →
      ∀ (A B U Z : Finset V) (a t h ℓ : ℕ), Disjoint A B → Disjoint A U → Disjoint B U →
      A∪B∪U=univ → Z⊆U → U.card≤a → Z.card≤u →
      D≤A.card+a → A.card≤D+a → D≤B.card+a → B.card≤D+a →
      (∀ v∈A, D≤(G.neighborFinset v∩A).card+a) → (∀ v∈B, D≤(G.neighborFinset v∩B).card+a) →
      (∀ v∉Z, D-G.degree v≤h) → (∀ v∈Z, ℓ≤D-G.degree v) →
      (5*a:ℝ)≤ε*D → 5*a+(2*u+82)+ℓ<t → 2*D+3*ℓ≤2*ℓ*ℓ →
      2*t+a+h≤D → 300*(a+t+1)≤D+1 → 300*(1+h+u)≤D+1 → 18*(1+u)*(a+t)≤D →
      ∃ (A' B' T : Finset V) (O' : V → Finset (Fin (D+1)))
        (p : ListEdgeColoring (touchingCenters G Z) (omissionPalette c O')),
        A⊆A' ∧ B⊆B' ∧ T⊆U ∧ Disjoint A' B' ∧ Disjoint A' (Z∪T) ∧ Disjoint B' (Z∪T) ∧
        A'∪B'∪(Z∪T)=univ ∧ LegalOmissions c O' ∧ (Fintype.card V+1<2*D → O'=O) ∧
        Nonempty (PhysicalCrossingTree G A' B' Z D p.free) := by
  classical
  obtain ⟨ε,pos,N,sep⟩ := marked_crossings_of_separator (2*u+82)
  refine ⟨ε,pos,max N 2700,?_⟩
  intro V _ G _ D Y c O hc hO hY hYs big cap order room A B U Z a t h ℓ ab au bu cover zu us zs
    lowerA upperA lowerB upperB left right low high classScale gap capacity move rScale fScale hScale
  have unionSize : A.card+B.card≤Fintype.card V := by
    rw [←card_union_of_disjoint ab];exact card_le_univ _
  have gamma : ((2*D-Fintype.card V:ℕ):ℝ)≤ε*D := (by
    exact_mod_cast (show 2*D-Fintype.card V≤5*a by omega) : ((2*D-Fintype.card V:ℕ):ℝ)≤((5*a:ℕ):ℝ)).trans
      (by simpa only [Nat.cast_mul,Nat.cast_ofNat] using classScale)
  have huge : 2700≤D := (le_max_right ..).trans big
  have S (i) := class_bound_from_dense_cores c A B U cover upperA upperB us left right i
  obtain ⟨O',hO',keep,⟨p⟩⟩ := prepare_marked_stars c hc hO Z (by omega) cap order room hY hYs
    (fun l => by have := S l;change colorClassSize (fun v => c v) l≤5*a at this;omega)
    (fun v hv => by_contra (fun hn => by have := low v hn;omega)) (by omega)
  obtain ⟨X,extras,forbids,row⟩ := marked_star_exclusions c hO' Z p h low
  obtain ⟨A',B',T,aa,bb,tu,ab',az,bz,zt,part,loadA,loadB,centers⟩ :=
    enlarge_small_deficiency_cores D a t h A B U Z ab au bu zu cover us cap
      (fun v hv => by have := low v (mem_sdiff.mp hv).2;omega) move left right
  have YT : T⊆Z∪T := subset_union_right
  have ca := card_le_card aa
  have cb := card_le_card bb
  have na (v) : (G.neighborFinset v∩A).card≤(G.neighborFinset v∩A').card :=
    card_le_card (fun _ hw => mem_inter.mpr ⟨(mem_inter.mp hw).1,aa (mem_inter.mp hw).2⟩)
  have nb (v) : (G.neighborFinset v∩B).card≤(G.neighborFinset v∩B').card :=
    card_le_card (fun _ hw => mem_inter.mpr ⟨(mem_inter.mp hw).1,bb (mem_inter.mp hw).2⟩)
  have ra (v) (hv : v∈T) := (centers v hv).1.trans (na v)
  have rb (v) (hv : v∈T) := (centers v hv).2.trans (nb v)
  obtain ⟨F,L,R,middle,oldAway,load⟩ := protected_small_deficiency_crossings cap order A' B' (Z∪T) T
    ab' az bz part (by omega) (by omega) (by omega) YT
    (fun v hv => high _ ((mem_union.mp (mem_sdiff.mp hv).1).resolve_right (mem_sdiff.mp hv).2)) capacity
    (fun v hv => (by omega : ℓ≤t).trans (ra v hv)) (fun v hv => (by omega : ℓ≤t).trans (rb v hv))
    loadA loadB (by omega)
  let M := markedLabels F.path c
  have m : M.card≤27 := markedLabels_card ..
  have lm : Fintype.card ↥M=M.card := Fintype.card_coe _
  have split : A'∪B'∪T∪Z=univ := by rw [←part];ext v;simp only [mem_union];tauto
  obtain ⟨Q,H,card,clear,dis,cross⟩ := sep c hc ((le_max_left ..).trans big) cap order room gamma A' B' T Z
    ab' (az.mono_right YT) (bz.symm.mono_left YT) split F ℓ L R middle (fun i : M => i.val)
    (fun i => X i.val) (by omega) (fun l => by have := extras l.val;omega)
    (fun l => (by exact_mod_cast S l.val : (sz c l.val : ℝ)≤5*a).trans classScale)
    (fun l => by have := S l.val;constructor <;> omega)
    (fun l v hv => by have := S l.val;have x := ra v hv;have y := rb v hv;constructor <;> omega)
  refine ⟨A',B',T,O',p,aa,bb,tu,ab',az,bz,part,hO',keep,?_⟩
  have oldClean (j v) (hv : (F.path j).Touches v) : v∉Z := by
    rcases mem_union.mp (oldAway j v hv) with a'|vt
    · rcases mem_union.mp a' with ha|hb
      · exact fun hz => Finset.disjoint_left.mp az ha (mem_union_left _ hz)
      · exact fun hz => Finset.disjoint_left.mp bz hb (mem_union_left _ hz)
    · exact fun hz => Finset.disjoint_left.mp zt hz vt
  have guard (l : M) (v) (hv : (Q l).path.Touches v) := Finset.disjoint_left.mp (clear l)
    (mem_filter.mpr ⟨mem_univ _,hv⟩)
  apply physical_tree_of_marked_crossings F c H M Q (by omega) rfl L R (fun j _ => oldClean j)
    (fun l v hv hz => guard l v hv (mem_union_right _ hz)) dis cross p.free X (a+t) (1+h+u) (1+u)
    (by omega) load rScale fScale hScale (fun l => (extras l).trans (by omega)) forbids
    (fun v hv => (row v hv).trans (by omega))
  intro i v hv
  by_contra absent
  have nz : v∉Z := fun hz => guard i v hv (mem_union_right _ hz)
  rcases forbids v nz i.val absent with eq|other
  · exact guard i v hv (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,eq⟩)))
  · exact guard i v hv (mem_union_left _ (mem_union_right _ other))
end Conformability.CrossingSelection
