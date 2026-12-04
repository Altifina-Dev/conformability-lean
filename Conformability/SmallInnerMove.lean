import Conformability.OneCoreBoundaryChoice
import Conformability.Parity

namespace Conformability

open SimpleGraph Finset
open scoped Classical
open private switch_card from Conformability.OneCoreBoundaryChoice
open private count_le_degree from Conformability.CoreBoundaryMove

/-- Count the classes of the wrong parity when the shore may also have
fewer than Δ+1 vertices. Its nonsingleton positions are pairs above that
size and empty classes below it. -/
def shoreParityDemand (D s : ℕ) :=
  let b := s-(D+1)+(D+1-s)
  if s%2=1 then b else D+1-b

private theorem shoreDefParity {V : Type*} [Fintype V] (J : SimpleGraph V) [DecidableRel J.Adj] (D : ℕ)
    (cap : ∀ v, J.degree v ≤ D) (size : Fintype.card V ≤ 2*(D+1)) :
    deficiency J D%2=shoreParityDemand D (Fintype.card V)%2 := by
  classical
  let s := Fintype.card V
  have count := deficiency_add_sum_degrees J cap
  rw [J.sum_degrees_eq_twice_card_edges] at count
  have par : deficiency J D%2=(s*D)%2 := by dsimp [s]; omega
  rw [par,Nat.mul_mod]
  change _ = (shoreParityDemand D s)%2
  have size' : s ≤ 2*(D+1) := size
  by_cases o : s%2=1
  · simp only [shoreParityDemand,o,ite_true,one_mul,Nat.mod_mod]
    omega
  · have z : s%2=0 := by omega
    simp only [shoreParityDemand,z,reduceCtorEq,ite_false,zero_mul,Nat.zero_mod]
    omega

/-- A nonempty simple graph with at most Δ vertices has deficiency at
least Δ. This also supplies the sharper obstruction below odd target. -/
theorem deficient_short_shore {V : Type*} [Fintype V] (J : SimpleGraph V) [DecidableRel J.Adj]
    (D : ℕ) (pos : 2 ≤ Fintype.card V) (short : Fintype.card V ≤ D) :
    D ≤ deficiency J D ∧ D+1-Fintype.card V < deficiency J D := by
  classical
  let n := Fintype.card V
  have each (v : V) : D+1-n ≤ D-J.degree v := by
    have := J.degree_lt_card_verts v
    dsimp [n]; omega
  have all := sum_le_sum (s := (univ : Finset V)) (fun v _ => each v)
  change _ ≤ deficiency J D at all
  simp only [sum_const,card_univ,nsmul_eq_mul] at all
  have eq : n+(D+1-n)=D+1 := Nat.add_sub_of_le (by dsimp [n]; omega)
  have cut : 1 ≤ D+1-n := by dsimp [n]; omega
  have npos : 2 ≤ n := pos
  change n*(D+1-n) ≤ deficiency J D at all
  have lower := Nat.mul_le_mul_right (D+1-n-1) (show 1≤n by omega)
  have idn := Nat.mul_sub_left_distrib n (D+1-n) 1
  constructor <;> nlinarith [Nat.sub_add_cancel cut]

/-- Step 2 either leaves the original range for prescribing parity, or
produces a small odd core, or an even core after at most one move. The
strict slack after a move excludes the exceptional exterior star. -/
theorem small_inner_move {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : ℕ) (S : Finset V) (cap : ∀ v, G.degree v ≤ D) (size : 3≤S.card) (limit : S.card ≤ 2*D)
    (light : ∀ v, 2*boundaryLoad G D S v ≤ D) :
    let e := deficiency (G.induce (S : Set V)) D
    let p := shoreParityDemand D S.card
    ((Odd S.card → p<e ∧ ∀ v, 2*boundaryLoad G D S v ≤ e+p) ∧ (Even S.card → min p (D-2)<e)) ∨
    (Odd S.card ∧ D+1+e ≤ S.card) ∨
    ∃ T : Finset V, (T=S ∨ ∃ v, T=switchCore S v) ∧ Even T.card ∧ D+1 ≤ T.card ∧
      deficiency (G.induce (T : Set V)) D+2 ≤ D ∧ T.card+deficiency (G.induce (T : Set V)) D≤2*(D+1) ∧
      (T.card+deficiency (G.induce (T : Set V)) D < 2*(D+1) ∨ ∀ v, 2*boundaryLoad G D T v ≤ D) := by
  classical
  let e := deficiency (G.induce (S : Set V)) D
  let p := shoreParityDemand D S.card
  change ((_ → p<e ∧ _) ∧ (_ → _<e)) ∨ _ ∨ _
  have parity : e%2=p%2 := by
    have h := shoreDefParity (G.induce (S : Set V)) D (fun v => (degreeInto_induce G S v).le.trans
      ((count_le_degree G S v.val).trans (cap _))) (by simp; omega)
    simpa [e,p] using h
  have longEnough (T : Finset V) (two : 2≤T.card) (small : deficiency (G.induce (T : Set V)) D < D) : D+1≤T.card := by
    by_contra! h
    have a := (deficient_short_shore (G.induce (T : Set V)) D (by simpa using two) (by simpa using h)).1
    omega
  by_cases odd : Odd S.card
  · have o := Nat.odd_iff.mp odd
    have pv : p=S.card-(D+1)+(D+1-S.card) := by simp [p,shoreParityDemand,o]
    by_cases small : e≤p
    · right; left
      refine ⟨odd,?_⟩
      by_cases sh : S.card≤D
      · have a := (deficient_short_shore (G.induce (S : Set V)) D (by simp;omega) (by simpa using sh)).2
        have same : Fintype.card ↥(S : Set V) = S.card := Fintype.card_coe S
        change D+1-Fintype.card ↥(S : Set V) < e at a
        omega
      · omega
    by_cases heavier : ∃ v, e+p<2*boundaryLoad G D S v
    · obtain ⟨v,hv⟩ := heavier
      have move := switch_core_deficiency G D cap S v
      change _ + 2*boundaryLoad G D S v=e+D at move
      have card := switch_card S v
      let T := switchCore S v
      change T.card+1=S.card ∨ T.card=S.card+1 at card
      change deficiency (G.induce (T : Set V)) D + _=e+D at move
      have dec : deficiency (G.induce (T : Set V)) D+p+2≤D := by omega
      exact .inr (.inr ⟨T,.inr ⟨v,rfl⟩,Nat.even_iff.mpr (by omega),longEnough T (by omega) (by omega),
        by omega,by omega,.inl (by omega)⟩)
    · exact .inl ⟨fun _ => ⟨by omega,fun v => le_of_not_gt (fun h => heavier ⟨v,h⟩)⟩,
        fun h => by have := Nat.even_iff.mp h; omega⟩
  · have even := Nat.not_odd_iff_even.mp odd
    have z := Nat.even_iff.mp even
    have pv : p=D+1-(S.card-(D+1)+(D+1-S.card)) := by simp [p,shoreParityDemand,z]
    by_cases small : e≤min p (D-2)
    · have hD : 2≤D := by omega
      exact .inr (.inr ⟨S,.inl rfl,even,longEnough S (by omega) (by change e<D;omega),
        (by change e+2≤D;omega),(by change S.card+e≤_;omega),.inr light⟩)
    · exact .inl ⟨fun h => (odd h).elim,fun _ => by omega⟩

end Conformability
