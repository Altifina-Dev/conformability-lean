import Conformability.TwoCoreFinishScale

namespace Conformability.CrossingSelection

/-- Choose the two full-vertex thresholds on one integer scale. The smaller
one detects a linearly large deficient set on a core. -/
theorem terminal_cut_scale {D K k a : ℕ} (bigK : 10000≤K) (kp : 0<k) (kk : k≤K)
    (bigD : K^8≤D) (original : a≤D/K^8) :
    ∃ s t : ℕ, a<s ∧ s≤t ∧ t≤D/k ∧ 10*(2*(a+s)+t)<D ∧
      4*(2*(a+s))+2+2*(2*(a+s))*(D/t)<t ∧
      4*(2*a)+2+2*(2*a)*(D/s)<s ∧ D≤2*K^3*s ∧ (2*(a+s)+t+1)*K≤6*D := by
  let u := D/K^8
  let s := K^5*u
  let t := K^7*u
  have Kp : 0<K := by omega
  have K8 : 0<K^8 := pow_pos Kp _
  have u1 : 0<u := (Nat.div_pos (by exact bigD) K8)
  have au : a≤u := original
  have low : u*K^8≤D := Nat.div_mul_le_self ..
  have upper : D≤2*u*K^8 := by
    have r := Nat.mod_lt D K8
    have d := Nat.mod_add_div D (K^8)
    have h := Nat.mul_le_mul_right (K^8) (show 1≤u by omega)
    change D%K^8+K^8*u=D at d
    nlinarith only [r,d,h]
  have k2 : 18+16*K<K^2 := by
    have h := Nat.mul_le_mul_right K bigK
    nlinarith only [h,bigK]
  have k3 : 0<K^3 := pow_pos Kp _
  have k5 : 1<K^5 := one_lt_pow₀ (by omega : 1<K) (by decide)
  have st : s*K^2=t := by dsimp [s,t];ring
  have tu : t*K=u*K^8 := by dsimp [t];ring
  have su : s*K^3=u*K^8 := by dsimp [s];ring
  have us : u<s := lt_of_le_of_lt (by simp : u≤1*u) (by simpa only [s] using Nat.mul_lt_mul_of_pos_right k5 u1)
  have spos : 0<s := by omega
  have sle : s≤t := st ▸ Nat.le_mul_of_pos_right s (pow_pos Kp 2)
  have tpos : 0<t := by omega
  have tk : t*K≤D := tu.trans_le low
  have upperT : D≤2*K*t := upper.trans_eq (by dsimp [t];ring)
  have upperS : D≤2*K^3*s := upper.trans_eq (by dsimp [s];ring)
  have rt : D/t≤2*K := (Nat.div_le_div_right upperT).trans_eq (Nat.mul_div_cancel _ tpos)
  have rs : D/s≤2*K^3 := (Nat.div_le_div_right upperS).trans_eq (Nat.mul_div_cancel _ spos)
  have tiny : 2*(a+s)≤4*s := by omega
  have num1 := Nat.mul_le_mul (Nat.mul_le_mul_left 2 tiny) rt
  have scale1 := Nat.mul_lt_mul_of_pos_right k2 spos
  have few : 4*(2*(a+s))+2+2*(2*(a+s))*(D/t)<t := by
    nlinarith only [num1,scale1,tiny,spos,st]
  have k18 : 18<K^2 := by omega
  have k5big : 10+8*K^3<K^5 := by
    have m := Nat.mul_lt_mul_of_pos_right k18 k3
    nlinarith only [m,k3]
  have scale2 := Nat.mul_lt_mul_of_pos_right k5big u1
  have num2 := Nat.mul_le_mul (Nat.mul_le_mul_left 4 au) rs
  have many : 4*(2*a)+2+2*(2*a)*(D/s)<s := by
    dsimp [s] at num2 ⊢
    nlinarith only [num2,au,u1,scale2]
  have num : 2*(a+s)+t≤5*t := by omega
  have t50 : 50*t<t*K := by simpa [Nat.mul_comm] using Nat.mul_lt_mul_of_pos_left (by omega : 50<K) tpos
  refine ⟨s,t,au.trans_lt us,sle,(Nat.le_div_iff_mul_le kp).mpr ((Nat.mul_le_mul_left t kk).trans tk),by omega,
    few,many,upperS,?_⟩
  have mult := Nat.mul_le_mul_right K (show 2*(a+s)+t+1≤6*t by omega)
  nlinarith only [mult,tk]

end Conformability.CrossingSelection
