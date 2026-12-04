import Conformability.WeightedCutTest
import Conformability.SmallTwoCoreConsequence
import Conformability.TerminalCutGeometry
import Conformability.TerminalCutScale

namespace Conformability.CrossingSelection
open SimpleGraph Finset
open scoped Classical

/-- The two-core theorem follows from the one remaining assertion of Section
4.3 on a core whose linearly many deficient vertices have total loss above D. -/
theorem two_cores_of_large_deficient_shore
    (heavy : ∀ τ : ℝ, 0<τ → ∃ β : ℝ, 0<β ∧ ∃ N : ℕ, ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
      (D a : ℕ), N≤D → (a+1:ℝ)≤β*D → Admissible G D → (∀ v, G.degree v≤D) → n+1=2*D →
      (∀ v w, v≠w → G.degree v<D → G.degree w<D → G.Adj v w) →
      ∀ A B : Finset (Fin n), Disjoint A B → D≤A.card+a → D≤B.card+a →
      (∀ v∈A, D≤degreeInto G A v+a) → (∀ v∈B, D≤degreeInto G B v+a) →
      τ*D≤((A.filter (fun v => G.degree v<D)).card:ℝ) → D+1≤ShoreCount.lost G D A →
      Nonempty (TotalColoring G (D+1))) : TwoCores := by
  obtain ⟨k,kl,γ,gp,Nc,cut⟩ := weighted_cut_test
  obtain ⟨δ,dp,Ns,small⟩ := small_two_core_theorem
  obtain ⟨m,more⟩ := exists_nat_gt (6/γ)
  let K := max k m
  have kk : k≤K := le_max_left ..
  have Kbig : 10000≤K := kl.trans kk
  have posK : 0<K := by omega
  have kr : (0:ℝ)<K := by exact_mod_cast posK
  have rate : (6:ℝ)≤γ*K := by
    have q := (div_lt_iff₀ gp).mp more
    have inc : (m:ℝ)≤K := by exact_mod_cast (le_max_right k m)
    nlinarith only [q,mul_le_mul_of_nonneg_left inc gp.le]
  let τ : ℝ := 1/(2*(K:ℝ)^3)
  have tp : 0<τ := by dsimp [τ];positivity
  obtain ⟨β,bp,Nh,large⟩ := heavy τ tp
  let θ : ℝ := min β (min δ (1/(K:ℝ)^8))
  have θp : 0<θ := lt_min bp (lt_min dp (by positivity))
  obtain ⟨η,ep,Ne,errors⟩ := integer_two_core_error θ θp
  let n₀ := max (max Nc Ns) (max (max Nh Ne) (K^8))
  refine ⟨η,ep,2*n₀,?_⟩
  intro n big G dg D S A B U order ad ab _ _ partition _ ca cb da db branch
  have nd : n₀≤D := by omega
  have dsmall : Ns≤D := (le_max_right ..).trans ((le_max_left ..).trans nd)
  have dcut : Nc≤D := (le_max_left ..).trans ((le_max_left ..).trans nd)
  have dheavy : Nh≤D := (le_max_left ..).trans ((le_max_left ..).trans ((le_max_right ..).trans nd))
  have derror : Ne≤D := (le_max_right ..).trans ((le_max_left ..).trans ((le_max_right ..).trans nd))
  have dsize : K^8≤D := (le_max_right ..).trans ((le_max_right ..).trans nd)
  have cap (v) : G.degree v≤D := G.degree_le_maxDegree v
  obtain ⟨a,loss,la,lb,left,right⟩ := errors G D derror A B ca cb da db
  have mulB {z : ℝ} (hz : θ≤z) : (a+1:ℝ)≤z*D :=
    loss.trans (mul_le_mul_of_nonneg_right hz (Nat.cast_nonneg D))
  have range : Fintype.card (Fin n)+1≤2*D := by rwa [Fintype.card_fin]
  rcases branch with ⟨_,exactOrder,clique⟩|deficient
  · have ks : (0:ℝ)<(K:ℝ)^8 := pow_pos kr _
    have bound := mulB ((min_le_right ..).trans (min_le_right ..) : θ≤1/(K:ℝ)^8)
    have aa : a≤D/K^8 := by
      apply (Nat.le_div_iff_mul_le (pow_pos posK _)).mpr
      have div : (a:ℝ)+1≤D/(K:ℝ)^8 := by simpa [div_eq_mul_inv,mul_comm] using bound
      have prod := (le_div_iff₀ ks).mp div
      exact_mod_cast (show (a:ℝ)*K^8≤D by nlinarith only [prod,ks])
    obtain ⟨s,t,as',st,clip,scale,fr,mr,ss,gs⟩ := terminal_cut_scale Kbig (by omega : 0<k) kk dsize aa
    have paid : τ*D≤(s:ℝ) := by
      have realS : (D:ℝ)≤2*(K:ℝ)^3*s := by exact_mod_cast ss
      have p : 0<2*(K:ℝ)^3 := by positivity
      have div := (div_le_iff₀ p).mpr (by nlinarith only [realS] : (D:ℝ)≤s*(2*(K:ℝ)^3))
      simpa [τ,div_eq_mul_inv,mul_comm] using div
    have geom := terminal_cut_geometry G D a s t (D/k) cap range clique A B ab la lb left right as' st clip scale fr mr
    rcases geom with ⟨W,X,which,many,high⟩|⟨L,R,E,T,lr,ly,p,sub,es,ll,rl,ld,rd,eligible,enough⟩
    · have sufficient : τ*D≤((W.filter (fun v => G.degree v<D)).card:ℝ) := paid.trans (by exact_mod_cast many)
      rcases which with ⟨ow,ox⟩|⟨ow,ox⟩ <;> subst W <;> subst X
      · exact large G D a dheavy (mulB (min_le_left ..)) ad cap exactOrder.symm clique A B ab la lb left right sufficient high
      · exact large G D a dheavy (mulB (min_le_left ..)) ad cap exactOrder.symm clique B A ab.symm lb la right left sufficient high
    · let g := 2*(a+s)+t
      have realG : ((g:ℝ)+1)*K≤6*D := by exact_mod_cast gs
      have smallG : (g+1:ℝ)≤γ*D := by
        apply le_of_mul_le_mul_right _ kr
        nlinarith only [realG,mul_le_mul_of_nonneg_right rate (Nat.cast_nonneg D)]
      exact cut G D g dcut smallG ad cap range L R E T lr ly p sub es ll rl ld rd eligible enough
  · have incl : A∪B⊆S := partition ▸ subset_union_left
    exact small G D a dsmall (mulB ((min_le_right ..).trans (min_le_left ..))) ad cap range A B S ab incl deficient la lb left right

end Conformability.CrossingSelection
