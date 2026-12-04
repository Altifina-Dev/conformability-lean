import Conformability.LoadedCrossingPaths
import Conformability.OriginalCoreMarkedPaths
import Conformability.OriginalOrdinaryCrossings

namespace Conformability.CrossingSelection
open SimpleGraph Finset
open scoped Classical
open private cls sz from Conformability.SeparatorSwap
open private balanced_index from Conformability.OrdinaryCrossingTree

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {D : ℕ}

set_option maxHeartbeats 1500000 in
/-- The marked-path stage in the odd, small-deficiency case, starting
from the two original cores, an extremal coloring, and its legal boundary
omissions. The palette and the star coloring in the conclusion are the
same ones on which the constructed physical paths reserve their labels. -/
theorem loaded_small_deficiency_paths (u : ℕ) :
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
        (∃ R : PhysicalCrossingTree G A' B' Z D p.free, R.LoadAtMost (a+t+1)) := by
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
  apply loaded_physical_tree_of_marked_crossings F c H M Q (by omega) rfl L R (fun j _ => oldClean j)
    (fun l v hv hz => guard l v hv (mem_union_right _ hz)) dis cross p.free X (a+t) (1+h+u) (1+u)
    (by omega) load rScale fScale hScale (fun l => (extras l).trans (by omega)) forbids
    (fun v hv => (row v hv).trans (by omega))
  intro i v hv
  by_contra absent
  have nz : v∉Z := fun hz => guard i v hv (mem_union_right _ hz)
  rcases forbids v nz i.val absent with eq|other
  · exact guard i v hv (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,eq⟩)))
  · exact guard i v hv (mem_union_left _ (mem_union_right _ other))
/-- The odd small-boundary case of the path construction with its original
asymptotic quantifiers. The tolerance for the two cores can be chosen
after the universal high-star scale. -/
theorem loaded_original_marked_paths (k : ℕ) (large : 10000≤k) :
    ∃ α : ℝ, 0<α ∧ ∃ N : ℕ, ∀ {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
      {D : ℕ} {Y : Finset V} (c : G.Coloring (Fin (D+1))) (O : V → Finset (Fin (D+1))),
      ExtremalSaturated Y c → LegalOmissions c O → (∀ v∈Y, G.degree v<D) →
      (2≤Y.card ∨ ∀ v, G.degree v<D → v∈Y) →
      N≤D → (∀ v, G.degree v≤D) → Fintype.card V+1≤2*D → D+1+deficiency G D≤Fintype.card V →
      ∀ (A B U : Finset V) (a : ℕ), Disjoint A B → Disjoint A U → Disjoint B U →
      A∪B∪U=univ → (a:ℝ)≤α*D → U.card≤a →
      D≤A.card+a → A.card≤D+a → D≤B.card+a → B.card≤D+a →
      (∀ v∈A, D≤(G.neighborFinset v∩A).card+a) → (∀ v∈B, D≤(G.neighborFinset v∩B).card+a) →
      ∃ (Z A' B' T : Finset V) (O' : V → Finset (Fin (D+1)))
        (p : ListEdgeColoring (touchingCenters G Z) (omissionPalette c O')),
        Z⊆U ∧ Z.card≤k ∧ (∀ v∉Z, D-G.degree v≤D/k) ∧ A⊆A' ∧ B⊆B' ∧ T⊆U ∧ Disjoint A' B' ∧
        Disjoint A' (Z∪T) ∧ Disjoint B' (Z∪T) ∧ A'∪B'∪(Z∪T)=univ ∧ LegalOmissions c O' ∧
        (Fintype.card V+1<2*D → O'=O) ∧ (∃ R : PhysicalCrossingTree G A' B' Z D p.free, R.LoadAtMost (a+D/(k*k)+1)) := by
  obtain ⟨ε,pos,N,paths⟩ := loaded_small_deficiency_paths k
  obtain ⟨M,scale⟩ := marked_path_scale k large
  let α : ℝ := min (ε/5) (1/(100*k*k))
  have kn : 0<k := by omega
  have kr : 0<(k:ℝ) := by exact_mod_cast kn
  have dm : 0<(100:ℝ)*k*k := by positivity
  have aP : 0<α := lt_min (by positivity) (one_div_pos.mpr dm)
  refine ⟨α,aP,max N M,?_⟩
  intro V _ G _ D Y c O hc hO hY hYs big cap order room A B U a ab au bu cover ascale us
    lowerA upperA lowerB upperB left right
  have small := (ascale.trans (mul_le_mul_of_nonneg_right (min_le_right (ε/5) _) (Nat.cast_nonneg D)))
  have tight := (ascale.trans (mul_le_mul_of_nonneg_right (min_le_left (ε/5) _) (Nat.cast_nonneg D)))
  have cs : 5*(a:ℝ)≤ε*D := by linarith
  have ak : ((100*a)*(k*k))≤D := by
    have hh : (a:ℝ)≤(D:ℝ)/(100*k*k) := by simpa [div_eq_mul_inv,mul_comm] using small
    have hh' := (le_div_iff₀ dm).mp hh
    exact_mod_cast (show (100*(a:ℝ))*((k:ℝ)*k)≤D by linarith)
  have cut : 100*a≤D/(k*k) := (Nat.le_div_iff_mul_le (Nat.mul_pos kn kn)).mpr ak
  obtain ⟨gap,capacity,move,rate,rows,cols,step⟩ := scale D ((le_max_right ..).trans big) a cut
  have aa : a≤D/k := by omega
  obtain ⟨Z,zu,zs,low,high⟩ := high_star_vertices D k a kn A B U cover aa (by omega) left right
  obtain ⟨A',B',T,O',p,aa',bb',tu,dis,az,bz,part,legal,keep,tree⟩ :=
    paths c O hc hO hY hYs ((le_max_left ..).trans big) cap order room A B U Z a
      (D/(k*k)) (D/k) (D/(k*k)/2) ab au bu cover zu us zs lowerA upperA lowerB upperB left right
      low (fun v hv => step.trans (high v hv).le) cs gap capacity move rate rows cols
  exact ⟨Z,A',B',T,O',p,zu,zs,low,aa',bb',tu,dis,az,bz,part,legal,keep,tree⟩
theorem loaded_ordinary_tree {A B Z : Finset V} (F : Family G A B D)
    (left : ∀ j e a, (F.path j).Uses e → (a.val∈e.val ↔ F.start j=a ∧ e=(F.path j).first))
    (right : ∀ j e b, (F.path j).Uses e → (b.val∈e.val ↔ F.finish j=b ∧ e=(F.path j).last))
    (clean : ∀ j v, (F.path j).Touches v → v∉Z)
    (P : V → Finset (Fin (D+1))) (r f h : ℕ) (large : 2700≤D+1) (order : Fintype.card V≤2*(D+1))
    (load : ∀ v, (univ.filter (fun j => (F.path j).Touches v)).card≤r)
    (rScale : 300*(r+1)≤D+1) (fScale : 300*f≤D+1) (hScale : 18*h*r≤D)
    (extras : ∀ l, (univ.filter (fun v => v∉Z ∧ l∉P v)).card≤h)
    (limited : ∀ v∉Z, (P v)ᶜ.card≤f) :
    ∃ R : PhysicalCrossingTree G A B Z D P, R.LoadAtMost (r+1) := by
  classical
  obtain ⟨c,small⟩ := balanced_index order
  have none : markedLabels F.path c=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro l hl
    have big := (mem_filter.mp hl).2
    let L := univ.filter (fun v => c v=l)
    let hit (v : V) := univ.filter (fun j => (F.path j).Touches v)
    have sub : classPaths F.path c l⊆L.biUnion hit := by
      intro j hj
      simp only [classPaths,mem_filter,mem_univ,true_and] at hj
      obtain ⟨v,hv,eq⟩ := hj
      exact mem_biUnion.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,eq⟩,mem_filter.mpr ⟨mem_univ _,hv⟩⟩
    have sum := (card_biUnion_le (s:=L) (t:=hit)).trans (sum_le_sum (fun v _ => load v))
    simp only [sum_const,Nat.nsmul_eq_mul] at sum
    have bd := (card_le_card sub).trans (sum.trans (Nat.mul_le_mul_right r (small l)))
    rw [Fintype.card_fin] at big
    omega
  let Q : (∅ : Finset (Fin (D+1))) → MarkedCrossing G A B := fun m => (notMem_empty _ m.property).elim
  let X (l : Fin (D+1)) := univ.filter (fun v => v∉Z ∧ l∉P v)
  apply loaded_physical_tree_of_marked_crossings F c univ ∅ Q (by simp) none.symm left right
    (fun j _ => clean j) (fun l => (notMem_empty _ l.property).elim)
    (fun l => (notMem_empty _ l.property).elim) (fun _ _ l => (notMem_empty _ l.property).elim) P X r f h
    large load rScale fScale hScale extras (fun v vz l h => Or.inr (mem_filter.mpr ⟨mem_univ _,vz,h⟩)) limited
  exact fun l => (notMem_empty _ l.property).elim
/-- Cases (1) and (2) of the physical path assignment. The initial even
palettes can come from either boundary preparation. The high stars and
their palettes are the ones that preparation actually colored. -/
theorem loaded_original_ordinary_paths (k : ℕ) (large : 10000≤k) :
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
        (∃ R : PhysicalCrossingTree G A' B' Z D P, R.LoadAtMost (a+D/(k*k)+1)) := by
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
  exact ⟨A',B',T,aa,bb,tu,ab',az,bz,part,loaded_ordinary_tree F L R oldClean P (a+t)
    (1+D/k+k) (10+k) (by omega) (by omega) load rate rows loss
    (fun i => (col i).trans (by omega)) (fun v hv => (row v hv).trans (by omega))⟩
end Conformability.CrossingSelection
