import Conformability.SelectedBoundaryPreparation
import Conformability.OneCoreSmallBranch
import Conformability.OneCoreScale
import Conformability.SplitMarkedCore
import Conformability.CompletionStatements

/-! The one-core sufficiency theorem of the supplied 3 December manuscript. -/

namespace Conformability

open SimpleGraph Finset
open scoped Classical

set_option maxHeartbeats 1300000 in
/-- Theorem 2.5. A sufficiently large admissible graph with a dense robust
core of small deficiency has a total coloring with Δ+1 colors. -/
theorem one_core_sufficiency : OneCore := by
  intro c b cp bp ℓ odd len
  obtain ⟨α,ap,small,loss⟩ := one_core_scale b bp ℓ
  obtain ⟨ε,ep,M,finish⟩ := finish_split_core b bp ℓ odd len
  let γ := min (1/4) (min c (min ε α))
  have gp : 0<γ := lt_min (by norm_num) (lt_min cp (lt_min ep ap))
  have gs : γ ≤ 1/4 := min_le_left ..
  have gc : γ ≤ c := (min_le_right ..).trans (min_le_left ..)
  have ge : γ ≤ ε := (min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))
  have ga : γ ≤ α := (min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..))
  obtain ⟨η,hη,N,prepare⟩ := selected_boundary_preparation γ gp gs
  obtain ⟨κ,kp,ku,ka,kc,ke,K,threshold⟩ := one_core_selection_scale α c η ap cp hη
  obtain ⟨Q,smallCase⟩ := small_one_core b (γ/4) bp (by positivity) (by linarith) ℓ odd len
  refine ⟨κ^2,sq_pos_of_pos kp,2*(max (max K Q) (max M N)),?_⟩
  intro n big G inst
  dsimp only
  intro W order adm size budget initial
  classical
  let D := G.maxDegree
  have cap (v) : G.degree v ≤ D := G.degree_le_maxDegree v
  have dnum : max (max K Q) (max M N) ≤ D := by change n+1 ≤ 2*D at order; omega
  obtain ⟨dp,root,cd,sqrt⟩ := threshold D (by omega)
  have dreal : 0 < (D:ℝ) := by exact_mod_cast dp
  have ordV : Fintype.card (Fin n)+1 ≤ 2*D := by simpa only [Fintype.card_fin] using order
  obtain ⟨S,near,_,large,natLarge,alt⟩ := selected_one_core G D W c (α/2) κ kp dp ku ka kc root cd
    cap ordV size budget
  let E := deficiency (G.induce (S : Set (Fin n))) D
  let p := boundaryParityTarget D S.card
  have inner : D+1 ≤ S.card := by omega
  have nS : S.card ≤ n := S.card_le_univ.trans (by simp)
  have ext : ((n-S.card:ℕ):ℝ) ≤ (1-γ/4)*D := by
    have rr : (n:ℝ)+1 ≤ 2*D := by exact_mod_cast order
    rw [Nat.cast_sub nS]
    nlinarith [mul_le_mul_of_nonneg_right gc dreal.le]
  by_cases easy : E ≤ p
  · apply smallCase D (by omega) G S W α adm cap ordV natLarge (by simpa only [Fintype.card_fin] using ext) easy
    · rcases alt with strict | ⟨_,light,_⟩
      · exact Or.inl strict
      · exact Or.inr light
    · exact small
    · exact loss
    · exact near.trans (by nlinarith [mul_pos ap dreal])
    · exact sqrt
    · exact initial
  · have higher : p<E := Nat.lt_of_not_ge easy
    rcases alt with strict | ⟨spent,light,bound⟩
    · exact False.elim (easy strict.le)
    let T := CoreOutside S
    let H := coreSplitGraph G S
    let J := G.induce (S : Set (Fin n))
    have capH := split_core_cap G S D cap
    have sz : Fintype.card ↥(S : Set (Fin n))=S.card := Fintype.card_coe S
    have ord := split_core_order S
    rw [Fintype.card_fin] at ord
    have cardT : Fintype.card T=n-S.card := by change Fintype.card (CoreOutside S)=_; omega
    let : Nonempty ↥(S : Set (Fin n)) := Fintype.card_pos_iff.mp (by omega)
    have orderH : Fintype.card ↥(S : Set (Fin n))+Fintype.card T+1 ≤ 2*D := by omega
    have sizeH : D+4 ≤ Fintype.card ↥(S : Set (Fin n)) := by omega
    have innerGap : γ/10000*D ≤ (Fintype.card ↥(S : Set (Fin n))-(D+1):ℕ) := by
      rw [sz,Nat.cast_sub inner]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right gc dreal.le]
    have extGap : (Fintype.card T:ℝ) ≤ (1-γ/10000)*(D+1:ℕ) := by
      rw [cardT]
      push_cast
      nlinarith [mul_nonneg gp.le dreal.le]
    have eqE : deficiency (shoreGraph H) D = E := core_deficiency_instance_eq J D
    have spentR : (E:ℝ) ≤ η*D^2 := (Nat.cast_le.mpr spent).trans (budget.trans (mul_le_mul_of_nonneg_right ke (sq_nonneg _)))
    have eqP : boundaryParityTarget D (Fintype.card ↥(S : Set (Fin n)))=p := congrArg _ sz
    obtain ⟨left,right⟩ := split_core_burdens G S D
    have burden (v) : 2*boundaryLoad G D S v ≤ min D (E+p) := le_min (light v) (bound higher v)
    obtain ⟨A,t,L,az,room,lo,rows,even,rm,cm,glue⟩ := prepare D (by omega) H capH sizeH orderH
      innerGap extGap (by rwa [eqE]) (by rwa [eqP,eqE]) (by
        intro s; rw [left s,eqP,eqE]; exact burden _) (by
        intro x; rw [right x,eqP,eqE]; exact burden _)
    apply finish G W S A D t α γ ge small loss (by omega) _ room (by omega) (by omega) lo initial L rows even rm cm glue
    nlinarith [mul_le_mul_of_nonneg_right ga dreal.le]

end Conformability
