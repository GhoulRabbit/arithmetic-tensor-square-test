import Orbit
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Data.Rat.Cast.Defs

/-! Rational lifting with an odd common denominator. The inverse
is built with the adjugate, without requiring an inverse over ℤ. -/
namespace Square157

variable {I J : Type}

abbrev ZM (I : Type) := ArraySq I ℤ
abbrev QM (I : Type) := ArraySq I ℚ
abbrev FM (I : Type) := ArraySq I F

def red (A : ZM I) : FM I := A.map ((↑) : ℤ → F)
def rat (A : ZM I) : QM I := A.map ((↑) : ℤ → ℚ)

/-- An odd common denominator and a specified residue matrix. -/
def Reduces (A : QM I) (a : FM I) : Prop :=
  ∃ (d : ℤ) (M : ZM I), (d : F) = 1 ∧ red M = a ∧ (d : ℚ) • A = rat M

theorem red_scale (d : ℤ) (M : ZM I) : red (d • M) = (d : F) • red M := by
  apply Matrix.ext
  intro i j
  simp [red, Matrix.smul_apply, smul_eq_mul]

theorem rat_scale (d : ℤ) (M : ZM I) : rat (d • M) = (d : ℚ) • rat M := by
  apply Matrix.ext
  intro i j
  simp [rat, Matrix.smul_apply, smul_eq_mul]

theorem unit_bit : ∀ x y : F, x * y = 1 → x = 1 := by
  change ∀ x y : Fin 2, x * y = 1 → x = 1
  decide +kernel

theorem odd_nonzero (d : ℤ) (h : (d : F) = 1) : (d : ℚ) ≠ 0 := by
  apply Int.cast_ne_zero.mpr
  intro hz
  subst d
  exact zero_ne_one ((Int.cast_zero (R := F)).symm.trans h)

section Matrices
variable [Fintype I] [DecidableEq I]

theorem red_det (M : ZM I) : (M.det : F) = (red M).det :=
  (Int.castRingHom F).map_det M

theorem red_adj (M : ZM I) : red M.adjugate = (red M).adjugate :=
  (Int.castRingHom F).map_adjugate M

theorem rat_det (M : ZM I) : (M.det : ℚ) = (rat M).det :=
  (Int.castRingHom ℚ).map_det M

theorem rat_adj (M : ZM I) : rat M.adjugate = (rat M).adjugate :=
  (Int.castRingHom ℚ).map_adjugate M

theorem residue_inverse (M : ZM I) (b : FM I) (hb : red M * b = 1) :
    (M.det : F) = 1 ∧ red M.adjugate = b := by
  have hd : (red M).det = 1 := by
    apply unit_bit _ b.det
    rw [← Matrix.det_mul, hb, Matrix.det_one]
  refine ⟨(red_det M).trans hd, ?_⟩
  rw [red_adj]
  calc
    (red M).adjugate = (red M).adjugate * (red M * b) := by rw [hb, mul_one]
    _ = b := by rw [← mul_assoc, Matrix.adjugate_mul, hd, one_smul, one_mul]

/-- A right inverse modulo two provides a two-sided rational inverse
with the prescribed reduction. -/
theorem inverse_lift {A : QM I} {a b : FM I} (h : Reduces A a) (hab : a * b = 1) :
    ∃ B : QM I, Reduces B b ∧ A * B = 1 ∧ B * A = 1 := by
  obtain ⟨d,M,hd,rfl,hM⟩ := h
  obtain ⟨hdM,hb⟩ := residue_inverse M b hab
  have hne := odd_nonzero M.det hdM
  refine ⟨(M.det : ℚ)⁻¹ • (d : ℚ) • rat M.adjugate, ?_, ?_, ?_⟩
  · refine ⟨M.det, d • M.adjugate, hdM, ?_, ?_⟩
    · rw [red_scale, hd, one_smul, hb]
    · rw [smul_smul, mul_inv_cancel₀ hne, one_smul, rat_scale]
  · rw [Matrix.mul_smul, Matrix.mul_smul, ← Matrix.smul_mul, hM, rat_adj,
       Matrix.mul_adjugate, ← rat_det, smul_smul, inv_mul_cancel₀ hne, one_smul]
  · rw [Matrix.smul_mul, Matrix.smul_mul, ← Matrix.mul_smul, hM, rat_adj,
       Matrix.adjugate_mul, ← rat_det, smul_smul, inv_mul_cancel₀ hne, one_smul]

end Matrices
end Square157
#print axioms Square157.inverse_lift
