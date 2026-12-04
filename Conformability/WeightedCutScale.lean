import Conformability.TwoCoreFinishScale

namespace Conformability.CrossingSelection

/-- All numerical margins used between the cut count and the weighted
boundary preparation, including the forbidden-path quota for each color. -/
theorem weighted_cut_scale {k D a e m x z : ℕ} (large : 10000≤k) (big : 100*k*k≤D)
    (tiny : 100*a≤D/(k*k)) (edges : e≤2*a*D) (order : 2*D≤m+2*a)
    (outer : x≤a) (high : z≤a) :
    let h := D/k
    4*a<D ∧ 2*a≤h ∧ 100≤D+1 ∧ 300*h≤D+1 ∧ 300*(1+2*a)≤D+1 ∧
    100*e≤(D/2)*D ∧ 4*e/D≤8*a ∧
    40*(2*(D+1)-m+x+z+(4+4*e/D)+8)≤h ∧
    ∀ q : ℕ, (D/2)*q≤4*(D/2)*h+2*(6*a*D) → q≤(D+1)/6 := by
  let h := D/k
  have kp : 0<k := by omega
  have base : 100*k≤h := (Nat.le_div_iff_mul_le kp).mpr big
  have hk : h*k≤D := Nat.div_mul_le_self ..
  have upper : 10000*h≤D := (Nat.mul_le_mul_right h large).trans (by simpa only [Nat.mul_comm h k] using hk)
  have cut := (Nat.le_div_iff_mul_le (Nat.mul_pos kp kp)).mp tiny
  have small : 100*a*k≤h := (Nat.le_div_iff_mul_le kp).mpr (by simpa only [Nat.mul_assoc] using cut)
  have many : 1000000*a≤h := calc
    _=(100*a)*10000 := by ring
    _≤(100*a)*k := Nat.mul_le_mul_left _ large
    _≤h := small
  have capd : 200*a≤D/2 := by omega
  have ratio : 4*e/D≤8*a := by
    have product : 4*e≤(8*a)*D := by nlinarith only [edges]
    calc 4*e/D≤(8*a*D)/D := Nat.div_le_div_right product
         _=8*a := Nat.mul_div_cancel _ (by omega)
  change 4*a<D ∧ 2*a≤h ∧ _ ∧ 300*h≤_ ∧ _ ∧ _ ∧ _ ∧ _≤h ∧ _
  refine ⟨by omega,by omega,by omega,by omega,by omega,?_,ratio,by omega,?_⟩
  · have := Nat.mul_le_mul_right D capd
    nlinarith only [this,edges]
  · intro q weight
    have dd : D≤3*(D/2) := by omega
    have loss := Nat.mul_le_mul_left (12*a) dd
    change (D/2)*q≤4*(D/2)*h+2*(6*a*D) at weight
    have cancel : (D/2)*q≤(D/2)*(4*h+36*a) := by nlinarith only [weight,loss]
    have rem := Nat.le_of_mul_le_mul_left cancel (by omega)
    omega

end Conformability.CrossingSelection
