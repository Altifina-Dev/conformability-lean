import Conformability.OneCoreBoundaryChoice

namespace Conformability.CrossingSelection
open SimpleGraph Finset
open scoped Classical
open private neighboring_targets switch_card from Conformability.OneCoreBoundaryChoice

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Minimize deficiency with both original cores fixed, then make at most
one boundary move. The resulting inner graph still has deficiency below
D and falls into one of the boundary preparation cases. -/
theorem prepare_two_core_boundary (D a : ℕ) (cap : ∀ v, G.degree v≤D) (order : Fintype.card V+1≤2*D)
    (A B W : Finset V) (ab : Disjoint A B) (inc : A∪B⊆W)
    (small : deficiency (G.induce (W : Set V)) D<D)
    (left : ∀ v∈A, D≤degreeInto G A v+a) (right : ∀ v∈B, D≤degreeInto G B v+a)
    (lowerA : D≤A.card+a) (lowerB : D≤B.card+a) (scale : 2*a+2≤D) :
    ∃ (S A' B' : Finset V), A'⊆A ∧ B'⊆B ∧ A'∪B'⊆S ∧ Disjoint A' B' ∧
      A.card≤A'.card+1 ∧ B.card≤B'.card+1 ∧ Sᶜ.card≤2*a+1 ∧ (S\(A'∪B')).card≤2*a+1 ∧
      (∀ v∈A', D≤degreeInto G A' v+(a+1)) ∧ (∀ v∈B', D≤degreeInto G B' v+(a+1)) ∧
      deficiency (G.induce (S : Set V)) D<D ∧
      (deficiency (G.induce (S : Set V)) D≤boundaryParityTarget D S.card ∨
        (boundaryParityTarget D S.card<deficiency (G.induce (S : Set V)) D ∧
          (∀ v, 2*boundaryLoad G D S v≤D) ∧
          ∀ v, 2*boundaryLoad G D S v≤deficiency (G.induce (S : Set V)) D+boundaryParityTarget D S.card)) := by
  classical
  let cost (S : Finset V) := deficiency (G.induce (S : Set V)) D
  let valid (n : ℕ) := ∃ S : Finset V, A∪B⊆S ∧ cost S=n
  have non : ∃ n, valid n := ⟨cost W,W,inc,rfl⟩
  obtain ⟨S,fix,eq⟩ := Nat.find_spec non
  have optimal {T : Finset V} (accept : A∪B⊆T) : cost S≤cost T := eq ▸ Nat.find_min' non ⟨T,accept,rfl⟩
  have csmall : cost S<D := (optimal inc).trans_lt small
  have fixed (v) (hv : v∈A∪B) : boundaryLoad G D S v≤a := by
    have inS := fix hv
    rw [boundaryLoad,ite_eq_left inS]
    have mono {K : Finset V} (k : K⊆S) : degreeInto G K v≤degreeInto G S v := card_le_card (filter_subset_filter _ k)
    rcases mem_union.mp hv with ha|hb
    · have := left v ha;have := mono (subset_union_left.trans fix : A⊆S);omega
    · have := right v hb;have := mono (subset_union_right.trans fix : B⊆S);omega
  have light (v : V) : 2*boundaryLoad G D S v≤D := by
    by_cases inAB : v∈A∪B
    · have := fixed v inAB;omega
    have keep : A∪B⊆switchCore S v := by
      intro w hw
      have ne : w≠v := fun eq => inAB (eq ▸ hw)
      have hs := fix hw
      by_cases vv : v∈S <;> simp [switchCore,vv,hs,ne]
    have improve := optimal keep
    have delta := switch_core_deficiency G D cap S v
    change cost (switchCore S v)+2*boundaryLoad G D S v=cost S+D at delta
    omega
  have base : D+2≤S.card := by
    have z := card_le_card fix
    rw [card_union_of_disjoint ab] at z
    omega
  let p := boundaryParityTarget D S.card
  have choose : ∃ (T : Finset V), (S\T).card≤1 ∧ cost T<D ∧
      (cost T≤boundaryParityTarget D T.card ∨
        (boundaryParityTarget D T.card<cost T ∧ (∀ v, 2*boundaryLoad G D T v≤D) ∧
          ∀ v, 2*boundaryLoad G D T v≤cost T+boundaryParityTarget D T.card)) := by
    by_cases str : p<cost S ∧ ∃ v, cost S+p<2*boundaryLoad G D S v
    · obtain ⟨_,v,high⟩ := str
      let T := switchCore S v
      have d := switch_core_deficiency G D cap S v
      change cost T+2*boundaryLoad G D S v=cost S+D at d
      have sOrd := card_le_univ S
      have t := neighboring_targets D S.card T.card base (by omega) (switch_card S v)
      change D≤p+boundaryParityTarget D T.card at t
      have gap : S\T⊆{v} := by
        intro w hw
        obtain ⟨ws,wt⟩ := mem_sdiff.mp hw
        by_contra miss
        have ne : w≠v := fun h => miss (mem_singleton.mpr h)
        by_cases vs : v∈S <;> exact wt (by simp [T,switchCore,vs,ws,ne])
      exact ⟨T,(card_le_card gap).trans (by simp),by omega,.inl (by omega)⟩
    · by_cases s : p<cost S
      · exact ⟨S,by simp,csmall,.inr ⟨s,light,fun v => by_contra
          (fun h => str ⟨s,v,lt_of_not_ge h⟩)⟩⟩
      · exact ⟨S,by simp,csmall,.inl (le_of_not_gt s)⟩
  obtain ⟨T,one,tsmall,branch⟩ := choose
  let A' := A∩T
  let B' := B∩T
  have asub : A⊆S := subset_union_left.trans fix
  have bsub : B⊆S := subset_union_right.trans fix
  have lost (K : Finset V) (ks : K⊆S) : (K\T).card≤1 := (card_le_card (show K\T⊆S\T from fun w hw =>
    mem_sdiff.mpr ⟨ks (mem_sdiff.mp hw).1,(mem_sdiff.mp hw).2⟩)).trans one
  have aSplit := card_sdiff_add_card_inter A T
  have bSplit := card_sdiff_add_card_inter B T
  have ar := lost A asub;have br := lost B bsub
  have nA : A.card≤A'.card+1 := by dsimp [A'];omega
  have nB : B.card≤B'.card+1 := by dsimp [B'];omega
  have dt : Disjoint A' B' := ab.mono inter_subset_left inter_subset_left
  have fit : A'∪B'⊆T := union_subset inter_subset_right inter_subset_right
  have size := card_le_card fit
  rw [card_union_of_disjoint dt] at size
  have exc := card_sdiff_add_card_eq_card fit
  rw [card_union_of_disjoint dt] at exc
  have tl := card_le_univ T
  have density (K : Finset V) (ks : K⊆S) (internal : ∀ v∈K, D≤degreeInto G K v+a)
      (v) (hv : v∈K∩T) : D≤degreeInto G (K∩T) v+(a+1) := by
    have sub : K.filter (G.Adj v)⊆(K∩T).filter (G.Adj v)∪(K\T) := by
      intro w hw
      obtain ⟨wk,adj⟩ := mem_filter.mp hw
      by_cases wt : w∈T
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_inter.mpr ⟨wk,wt⟩,adj⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨wk,wt⟩)
    have bound := (card_le_card sub).trans (card_union_le ..)
    change degreeInto G K v≤degreeInto G (K∩T) v+_ at bound
    have := lost K ks;have := internal v (mem_inter.mp hv).1;omega
  exact ⟨T,A',B',inter_subset_left,inter_subset_left,fit,dt,nA,nB,by rw [card_compl];omega,by omega,
    density A asub left,density B bsub right,tsmall,branch⟩
end Conformability.CrossingSelection
