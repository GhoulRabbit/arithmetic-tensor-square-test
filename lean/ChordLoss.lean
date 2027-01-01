import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Basic.Real.Basic

/-! Algebra in the chord estimate of Section 12. All quantities are real.
The integral, spectral-space and grid arguments are supplied in the text. -/

namespace Square157.ChordLoss

theorem trace_loss {x y δ : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hy : 0 ≤ y) (hy' : y ≤ 1) (hs : x + y ≤ 2 - δ / 2) :
    δ - δ ^ 2 / 4 ≤ (1 - x ^ 2) + (1 - y ^ 2) := by
  by_cases h : 1 ≤ x + y
  · have hp : 0 ≤ (2 - x - y - δ / 2) * (x + y - δ / 2) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [mul_nonneg (sub_nonneg.mpr hx') (sub_nonneg.mpr hy')]
  · nlinarith [mul_nonneg hx (sub_nonneg.mpr hx'), mul_nonneg hy (sub_nonneg.mpr hy'),
      sq_nonneg (δ - 2)]

theorem diagonal_order {w z : ℝ} (hw : 0 ≤ w) (h : w + |z| ≤ 1) :
    w ^ 2 * (1 + 3 * z ^ 2) ≤ (1 - z ^ 2) ^ 2 := by
  have t : z ^ 2 = |z| ^ 2 := (sq_abs z).symm
  have hz := abs_nonneg z
  have hv : 1 + 3 * z ^ 2 ≤ (1 + |z|) ^ 2 := by
    nlinarith [mul_nonneg hz (show 0 ≤ 1 - |z| by linarith)]
  have hq : w ^ 2 ≤ (1 - |z|) ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ 1 - |z| - w by linarith)
      (show 0 ≤ 1 - |z| + w by linarith)]
  calc
    _ ≤ (1 - |z|) ^ 2 * (1 + |z|) ^ 2 := mul_le_mul hq hv (by positivity) (by positivity)
    _ = _ := by rw [t]; ring

theorem determinant (w z : ℝ) :
    (1 - z ^ 2) ^ 2 * (w ^ 2 * (1 + 3 * z ^ 2)) -
      (2 * w * z * (1 - z ^ 2)) ^ 2 = w ^ 2 * (1 - z ^ 2) ^ 3 := by ring

theorem positive_pair {a b c x y t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : c ^ 2 ≤ a * b) (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : t ^ 2 ≤ x * y) :
    0 ≤ a * x + 2 * c * t + b * y := by
  have h1 : c ^ 2 * t ^ 2 ≤ a * b * (x * y) :=
    mul_le_mul hc ht (sq_nonneg _) (mul_nonneg ha hb)
  have h2 : (2 * c * t) ^ 2 ≤ (a * x + b * y) ^ 2 := by
    nlinarith only [h1, sq_nonneg (a * x - b * y)]
  have h3 := add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  by_contra! hh
  nlinarith only [hh, h2, h3, mul_pos (show 0 < -(a*x+2*c*t+b*y) by linarith)
    (show 0 < a*x+b*y-2*c*t by linarith)]

theorem weighted_trace {a b c B x y t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : c ^ 2 ≤ a * b) (hA : a + |c| ≤ B) (hB : b + |c| ≤ B)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : t ^ 2 ≤ x * y) :
    (a*b-c^2)*(x+y) ≤ B*(b*x+2*c*t+a*y) := by
  have h1 : 0 ≤ B*b-(a*b-c^2) := by
    nlinarith [mul_nonneg (show 0 ≤ B-a by linarith [abs_nonneg c]) hb, sq_nonneg c]
  have h2 : 0 ≤ B*a-(a*b-c^2) := by
    nlinarith [mul_nonneg (show 0 ≤ B-b by linarith [abs_nonneg c]) ha, sq_nonneg c]
  have h3 : |c| * |c| ≤ (B-a)*(B-b) := mul_le_mul
    (by linarith) (by linarith) (abs_nonneg _) (by linarith [abs_nonneg c])
  have h4 : 0 ≤ (B-a)*(B-b)-c^2 := by nlinarith [sq_abs c]
  have h5 : (B*c)^2 ≤ (B*b-(a*b-c^2))*(B*a-(a*b-c^2)) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hc) h4]
  nlinarith only [positive_pair h1 h2 h5 hx hy ht]

theorem moments :
    (1/12 : ℝ) - 2 * (1/180) + 1/840 + 2 * (1/120) - 2 * (1/1120) =
      89/1008 := by norm_num

theorem integrate_bound {E δ : ℝ}
    (h : 2 * E ≥ 4 * (δ - δ ^ 2 / 4) * (1/12)^2 / (89/1008)) :
    14 / 89 * (δ - δ ^ 2 / 4) ≤ E := by linarith

theorem one_eighth {E δ : ℝ} (hd : 0 ≤ δ)
    (h1 : 14 / 89 * (δ - δ ^ 2 / 4) ≤ E) (h2 : δ / 4 - 1 / 18 ≤ E) :
    δ / 8 ≤ E := by
  by_cases h : δ ≤ 1 / 2
  · nlinarith [mul_nonneg hd (sub_nonneg.mpr h)]
  · linarith

end Square157.ChordLoss
