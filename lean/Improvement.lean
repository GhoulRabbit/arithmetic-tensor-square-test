import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Strict universal gap in Section 3. The algebraic factorization
below avoids differentiating either radical. -/
namespace Square157
noncomputable section
open Real

def coeff (q : ℝ) : ℝ := 2 / (q * (q + √(q^2 - 4)))

def proposed (q : ℝ) : ℝ :=
  2 * (coeff q * log q + (1-coeff q) * log 2 +
    √((log q)^2 + (1-coeff q)^2 * (log (q/2))^2))

def earlier (q : ℝ) : ℝ :=
  2 * (coeff q + √(1 + (1-coeff q)^2)) * log q

private theorem factor (u : ℝ) (hu : 4/5 ≤ u) (hu' : u < 1) :
    u^2 < (u - (1 - √2/2)) * √(1+u^2) := by
  let c : ℝ := 1 - √2/2
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hc : 7/25 < c := by unfold c; nlinarith
  have hc' : c < 1/2 := by unfold c; nlinarith [Real.sqrt_nonneg 2]
  have hc2 : 2*c^2 - 4*c + 1 = 0 := by unfold c; nlinarith
  have hquad : 0 < 2*c*u^2 - u/2 + c^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hc.le) (sq_nonneg u),
      mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ u by linarith)]
  have hp : 0 < (1-u)*(2*c*u^2 - u/2 + c^2) := mul_pos (by linarith) hquad
  have hrad := Real.sq_sqrt (show 0 ≤ 1+u^2 by positivity)
  have hsq : (u^2)^2 < ((u-c) * √(1+u^2))^2 := by
    rw [mul_pow, hrad]
    apply sub_pos.mp
    calc
      0 < (1-u)*(2*c*u^2 - u/2 + c^2) := hp
      _ = (u-c)^2 * (1+u^2) - (u^2)^2 := by
        have ht : (2*c^2-4*c+1) * ((u^2+u)/2) = 0 := by rw [hc2, zero_mul]
        linear_combination -ht
  change u^2 < (u-c) * √(1+u^2)
  have hu0 : c ≤ u := hc'.le.trans (le_trans (by norm_num : (1:ℝ)/2 ≤ 4/5) hu)
  have hnn := mul_nonneg (sub_nonneg.mpr hu0) (Real.sqrt_nonneg (1+u^2))
  exact lt_of_not_ge fun hh => (not_le_of_gt hsq) (pow_le_pow_left₀ hnn hh 2)

private theorem radical (l b u : ℝ) :
    l + u^2*b ≤ √(1+u^2) * √(l^2+u^2*b^2) := by
  have hsq : (l + u^2*b)^2 ≤ (√(1+u^2) * √(l^2+u^2*b^2))^2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    nlinarith only [sq_nonneg (u*(l-b))]
  have hn := mul_nonneg (Real.sqrt_nonneg (1+u^2)) (Real.sqrt_nonneg (l^2+u^2*b^2))
  by_contra! h
  nlinarith only [hsq, h, hn]



private theorem large (q : ℝ) (hq : 3 ≤ q) :
    (2-√2)*log 2 < proposed q - earlier q := by
  let u := 1 - coeff q
  have hq0 : 0 < q := by linarith
  have hroot : 1 ≤ √(q^2-4) := by
    nlinarith [Real.sqrt_nonneg (q^2-4), Real.sq_sqrt (show 0 ≤ q^2-4 by nlinarith)]
  have hp : 0 < q * (q + √(q^2-4)) := by positivity
  have hu : 4/5 ≤ u := by
    have h : coeff q ≤ 1/5 := by
      apply (div_le_iff₀ hp).mpr
      nlinarith [mul_nonneg hq0.le (sub_nonneg.mpr hroot)]
    unfold u
    linarith
  have hu' : u < 1 := sub_lt_self 1 (div_pos (by norm_num) hp)
  have hk : 0 < log 2 := Real.log_pos (by norm_num)
  have hm := mul_lt_mul_of_pos_right (factor u hu hu') hk
  have hr := radical (log q) (log q-log 2) u
  have h := Real.sq_sqrt (show 0 ≤ 1+u^2 by positivity)
  unfold proposed earlier
  rw [Real.log_div hq0.ne' (by norm_num)]
  apply lt_of_mul_lt_mul_left _ (Real.sqrt_nonneg (1+u^2))
  dsimp [u] at hm hr h ⊢
  linear_combination 2 * hm + 2 * hr + 2 * log q * h

theorem strict_improvement (q : ℕ) (hq : 2 ≤ q) :
    (2-√2)*log 2 < proposed q - earlier q := by
  by_cases h : q = 2
  · subst q
    have hk : 0 < log 2 := Real.log_pos (by norm_num)
    have hcoeff : coeff 2 = 1/2 := by norm_num [coeff]
    have h1 : (5:ℝ)/4 < √2 := by
      nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
    have h2 : √(1+(1-1/2)^2) < (9:ℝ)/8 := by
      nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 1+(1-1/2)^2 by norm_num)]
    unfold proposed earlier
    rw [Nat.cast_ofNat, hcoeff, div_self (show (2:ℝ) ≠ 0 by norm_num),
      Real.log_one, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero,
      Real.sqrt_sq hk.le]
    nlinarith only [mul_lt_mul_of_pos_right h1 hk, mul_lt_mul_of_pos_right h2 hk]
  · apply large
    exact_mod_cast (show 3 ≤ q by omega)

end
end Square157
#print axioms Square157.strict_improvement
