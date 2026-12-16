/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import GeodesicFlowSL2.Geodesic
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

/-! # Hyperbolic elements, translation lengths and axes

For `g : SL(2, ℝ)` the translation length is the infimum of the displacements `dist z (g • z)`, and
the axis is the set of points where this infimum is attained. Mathlib calls a real matrix hyperbolic
if the discriminant of its characteristic polynomial is positive; for `g : SL(2, ℝ)` this means
`2 < |tr g|`.

* `exists_eq_conj_diagExp`: a hyperbolic `g` is `h * diagExp ℓ * h⁻¹` up to sign, where
  `ℓ > 0` is its translation length.
* `abs_trace_eq_two_mul_cosh`: `|tr g| = 2 * cosh (ℓ / 2)`.
* `abs_mul_translationLength_le`: `|k| * ℓ ≤ dist z (g ^ k • z)` for `k : ℤ`; for
  `k ≠ 0` equality holds exactly on the axis.
* The axis of `h * diagExp t * h⁻¹` with `t ≠ 0` is the geodesic `geodesic h`.
* `isHyperbolic_iff_translationLength_pos`: `g` is hyperbolic exactly when `ℓ > 0`. If `g` is not
  hyperbolic, the set called axis here is the set of fixed points of `g` in `ℍ`. It is empty for a
  parabolic matrix, a point for an elliptic one, and `ℍ` for `1` and `-1`.
-/
@[expose] public section
noncomputable section
namespace GeodesicFlowSL2
open Function Matrix Set Topology UpperHalfPlane
open scoped MatrixGroups

/-! ### Definitions -/

/-- The translation length of `g`: the infimum over `ℍ` of the displacement by `g`. -/
def translationLength (g : SL(2, ℝ)) : ℝ := ⨅ z : ℍ, dist z (g • z)

/-- The axis of `g`: the set of points whose displacement is the translation length. For elements
which are not hyperbolic this is the set of fixed points in `ℍ`. -/
def axis (g : SL(2, ℝ)) : Set ℍ := {z | dist z (g • z) = translationLength g}

/-- Membership in the axis. -/
theorem mem_axis {g : SL(2, ℝ)} {z : ℍ} : z ∈ axis g ↔ dist z (g • z) = translationLength g :=
  Iff.rfl

/-- The displacements of `g` are bounded from below by zero. -/
theorem bddBelow_displacement (g : SL(2, ℝ)) : BddBelow (range fun z : ℍ ↦ dist z (g • z)) :=
  ⟨0, by rintro _ ⟨z, rfl⟩; exact dist_nonneg⟩

/-- The translation length is nonnegative. -/
theorem translationLength_nonneg (g : SL(2, ℝ)) : 0 ≤ translationLength g :=
  Real.iInf_nonneg fun _ ↦ dist_nonneg

/-- The translation length bounds every displacement from below. -/
theorem translationLength_le (g : SL(2, ℝ)) (z : ℍ) : translationLength g ≤ dist z (g • z) :=
  ciInf_le (bddBelow_displacement g) z

/-- A matrix and its negative have the same translation length. -/
@[simp]
theorem translationLength_neg (g : SL(2, ℝ)) : translationLength (-g) = translationLength g := by
  simp only [translationLength, neg_smul_point]

/-- A matrix and its negative have the same axis. -/
@[simp]
theorem axis_neg (g : SL(2, ℝ)) : axis (-g) = axis g := by
  ext z
  rw [mem_axis, mem_axis, translationLength_neg, neg_smul_point]

/-- A real matrix of determinant one is hyperbolic exactly when its trace is larger than two in
absolute value. -/
theorem isHyperbolic_iff {g : SL(2, ℝ)} :
    (g : GL (Fin 2) ℝ).IsHyperbolic ↔ 2 < |(g : Matrix (Fin 2) (Fin 2) ℝ).trace| := by
  change 0 < (g : Matrix (Fin 2) (Fin 2) ℝ).discr ↔ _
  rw [Matrix.discr_fin_two, g.det_coe, mul_one, sub_pos, show (4 : ℝ) = 2 ^ 2 by norm_num, sq_lt_sq,
    abs_two]

/-! ### The displacement of a diagonal matrix -/

/-- The displacement of `z` by `diagExp t`. -/
theorem cosh_dist_diagExp_smul (t : ℝ) (z : ℍ) : Real.cosh (dist z (diagExp t • z)) =
    Real.cosh t + (Real.cosh t - 1) * (z.re / z.im) ^ 2 := by
  have hy := z.im_pos
  have hT := Real.exp_pos t
  rw [cosh_dist', re_diagExp_smul, im_diagExp_smul, Real.cosh_eq, Real.exp_neg]
  field_simp
  ring

/-- `diagExp t` moves every point by at least `|t|`. -/
theorem abs_le_dist_diagExp_smul (t : ℝ) (z : ℍ) : |t| ≤ dist z (diagExp t • z) := by
  rw [← abs_of_nonneg (dist_nonneg (x := z)), ← Real.cosh_le_cosh, cosh_dist_diagExp_smul]
  have := Real.one_le_cosh t
  nlinarith [sq_nonneg (z.re / z.im)]

/-- For `t ≠ 0` the points moved by exactly `|t|` are those of the imaginary axis. -/
theorem dist_diagExp_smul_eq_iff {t : ℝ} (ht : t ≠ 0) (z : ℍ) :
    dist z (diagExp t • z) = |t| ↔ z.re = 0 := by
  have h₁ := Real.one_lt_cosh.mpr ht
  rw [← Real.cosh_injOn.eq_iff (mem_Ici.mpr dist_nonneg) (mem_Ici.mpr (abs_nonneg t)),
    cosh_dist_diagExp_smul, Real.cosh_abs, add_eq_left, mul_eq_zero_iff_left (sub_pos.mpr h₁).ne',
    sq_eq_zero_iff, div_eq_zero_iff, or_iff_left z.im_ne_zero]

/-! ### Conjugation -/

/-- The displacement by `h * g * h⁻¹` at `z` is the displacement by `g` at `h⁻¹ • z`. -/
theorem dist_conj_smul (h g : SL(2, ℝ)) (z : ℍ) :
    dist z ((h * g * h⁻¹) • z) = dist (h⁻¹ • z) (g • h⁻¹ • z) := by
  rw [mul_smul, mul_smul, ← dist_smul h (h⁻¹ • z), smul_inv_smul]

/-- The translation length is invariant under conjugation. -/
@[simp]
theorem translationLength_conj (h g : SL(2, ℝ)) :
    translationLength (h * g * h⁻¹) = translationLength g := by
  simp only [translationLength, dist_conj_smul]
  exact (MulAction.toPerm h⁻¹).iInf_congr fun _ ↦ rfl

/-- The axis of `h * g * h⁻¹` is the image of the axis of `g` under `h`. -/
theorem mem_axis_conj {h g : SL(2, ℝ)} {z : ℍ} : z ∈ axis (h * g * h⁻¹) ↔ h⁻¹ • z ∈ axis g := by
  rw [mem_axis, mem_axis, dist_conj_smul, translationLength_conj]

/-- The translation length of `diagExp t` is `|t|`. -/
@[simp]
theorem translationLength_diagExp (t : ℝ) : translationLength (diagExp t) = |t| := by
  apply le_antisymm
  · refine (translationLength_le (diagExp t) I).trans_eq ?_
    simpa using dist_diagExp_smul_I 0 t
  · exact le_ciInf (abs_le_dist_diagExp_smul t)

/-- For `t ≠ 0` the axis of `h * diagExp t * h⁻¹` is the geodesic with matrix `h`. -/
theorem axis_conj_diagExp (h : SL(2, ℝ)) {t : ℝ} (ht : t ≠ 0) :
    axis (h * diagExp t * h⁻¹) = range (geodesic h) := by
  ext z
  rw [mem_axis_conj, mem_axis, translationLength_diagExp, dist_diagExp_smul_eq_iff ht]
  constructor
  · intro hz
    refine ⟨Real.log (h⁻¹ • z).im, ?_⟩
    rw [geodesic_eq_smul, ← eq_inv_smul_iff]
    apply ext_re_im
    · rw [hz, re_diagExp_smul, I_re, mul_zero]
    · rw [im_diagExp_smul, I_im, mul_one, Real.exp_log (im_pos _)]
  · rintro ⟨s, rfl⟩
    rw [geodesic_eq_smul, inv_smul_smul, re_diagExp_smul, I_re, mul_zero]

/-- `h * diagExp t * h⁻¹` translates the geodesic with matrix `h` by `t`. -/
theorem conj_diagExp_smul_geodesic (h : SL(2, ℝ)) (s t : ℝ) :
    (h * diagExp t * h⁻¹) • geodesic h s = geodesic h (t + s) := by
  rw [geodesic, geodesic, ← mul_smul, ← mul_assoc, inv_mul_cancel_right, mul_assoc, ← diagExp_add]

/-! ### Upper triangular matrices -/

/-- The upper triangular matrix with diagonal entries one and upper right entry `u`. -/
def unipotent (u : ℝ) : SL(2, ℝ) := ⟨!![1, u; 0, 1], by simp⟩

/-- The upper left entry of `unipotent u`. -/
@[simp] theorem unipotent_zero_zero (u : ℝ) : unipotent u 0 0 = 1 := rfl

/-- The upper right entry of `unipotent u`. -/
@[simp] theorem unipotent_zero_one (u : ℝ) : unipotent u 0 1 = u := rfl

/-- The lower left entry of `unipotent u`. -/
@[simp] theorem unipotent_one_zero (u : ℝ) : unipotent u 1 0 = 0 := rfl

/-- The lower right entry of `unipotent u`. -/
@[simp] theorem unipotent_one_one (u : ℝ) : unipotent u 1 1 = 1 := rfl

/-- The matrices `unipotent u` form a one-parameter subgroup. -/
theorem unipotent_add (u v : ℝ) : unipotent (u + v) = unipotent u * unipotent v := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, add_comm]

/-- The one-parameter subgroup `unipotent` starts at the identity. -/
@[simp]
theorem unipotent_zero : unipotent 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The inverse of `unipotent u` is `unipotent (-u)`. -/
theorem unipotent_neg (u : ℝ) : unipotent (-u) = (unipotent u)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← unipotent_add, neg_add_cancel, unipotent_zero]

/-- The one-parameter subgroup `unipotent` is continuous. -/
@[fun_prop]
theorem continuous_unipotent : Continuous unipotent := by
  apply continuous_SL2R <;> simp <;> fun_prop

/-- `unipotent u` acts on the upper half-plane as the translation by `u`. -/
theorem coe_unipotent_smul (u : ℝ) (z : ℍ) : (↑(unipotent u • z) : ℂ) = z + u := by
  rw [coe_smul_eq, num_eq, denom_eq]
  simp

/-- An upper triangular matrix of determinant one is, up to sign, the product of a diagonal and a
unipotent matrix. -/
theorem exists_eq_diagExp_mul_unipotent {g : SL(2, ℝ)} (hg : g 1 0 = 0) :
    ∃ t u : ℝ, g = diagExp t * unipotent u ∨ g = -(diagExp t * unipotent u) := by
  have hd : g 0 0 * g 1 1 = 1 := by simpa [hg] using det_eq_one g
  have ha : g 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hd
  have hd' : g 1 1 = (g 0 0)⁻¹ := eq_inv_of_mul_eq_one_right hd
  obtain ⟨t, ht⟩ : ∃ t, Real.exp (t / 2) = |g 0 0| :=
    ⟨2 * Real.log |g 0 0|, by
      rw [mul_div_cancel_left₀ _ two_ne_zero, Real.exp_log (abs_pos.mpr ha)]⟩
  refine ⟨t, g 0 1 / g 0 0, ?_⟩
  rcases abs_choice (g 0 0) with h | h
  · left
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Real.exp_neg, ht, h, hg, hd', mul_div_cancel₀ _ ha]
  · right
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Real.exp_neg, ht, h, hg, hd', mul_div_cancel₀ _ ha]

/-- Conjugation with `diagExp t` multiplies the parameter of a unipotent matrix by `exp t`. -/
theorem diagExp_mul_unipotent (t u : ℝ) :
    diagExp t * unipotent u = unipotent (Real.exp t * u) * diagExp t := by
  have h : Real.exp t * Real.exp (-(t / 2)) = Real.exp (t / 2) := by
    rw [← Real.exp_add]
    ring_nf
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, mul_right_comm _ u, h]

/-- Conjugation with `diagExp (-t)` multiplies the parameter of a unipotent matrix by `exp (-t)`. -/
theorem unipotent_mul_diagExp (t u : ℝ) :
    unipotent u * diagExp t = diagExp t * unipotent (Real.exp (-t) * u) := by
  rw [diagExp_mul_unipotent, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

/-- The square of `diagExp t * unipotent u`. -/
theorem diagExp_mul_unipotent_mul_self (t u : ℝ) :
    diagExp t * unipotent u * (diagExp t * unipotent u) =
      diagExp (t + t) * unipotent ((Real.exp (-t) + 1) * u) := by
  rw [mul_assoc, ← mul_assoc (unipotent u), unipotent_mul_diagExp, mul_assoc, ← unipotent_add,
    ← mul_assoc, ← diagExp_add, add_one_mul]

/-- For `t ≠ 0` the matrix `diagExp t * unipotent u` is conjugate to `diagExp t` by a unipotent
matrix. -/
theorem diagExp_mul_unipotent_eq_conj {t : ℝ} (ht : t ≠ 0) (u : ℝ) :
    ∃ v, diagExp t * unipotent u = unipotent v * diagExp t * (unipotent v)⁻¹ := by
  have h : 1 - Real.exp t ≠ 0 := by
    rw [sub_ne_zero, ne_comm, Ne, Real.exp_eq_one_iff]
    exact ht
  refine ⟨Real.exp t * u / (1 - Real.exp t), ?_⟩
  rw [← unipotent_neg, mul_assoc, diagExp_mul_unipotent t, diagExp_mul_unipotent t, ← mul_assoc,
    ← unipotent_add]
  congr 2
  field_simp
  ring

/-! ### Fixed points at infinity -/

/-- Every point at infinity is the image of `∞` under some matrix of determinant one. -/
theorem exists_smul_infty_eq (c : OnePoint ℝ) :
    ∃ h : SL(2, ℝ), (h : GL (Fin 2) ℝ) • (OnePoint.infty : OnePoint ℝ) = c := by
  cases c with
  | infty => exact ⟨1, by simp⟩
  | coe x =>
    let h : SL(2, ℝ) := ⟨!![x, -1; 1, 0], by simp⟩
    have h₀ : (h : GL (Fin 2) ℝ) 0 0 = x := rfl
    have h₁ : (h : GL (Fin 2) ℝ) 1 0 = 1 := rfl
    exact ⟨h, by rw [OnePoint.smul_infty_eq_ite, h₀, h₁, ite_eq_right one_ne_zero, div_one]⟩

/-- A matrix fixing the point `h • ∞` at infinity is upper triangular after conjugation with `h`. -/
theorem exists_eq_conj_of_smul_eq {g h : SL(2, ℝ)} {c : OnePoint ℝ}
    (hh : (h : GL (Fin 2) ℝ) • (OnePoint.infty : OnePoint ℝ) = c)
    (hg : (g : GL (Fin 2) ℝ) • c = c) : ∃ t u : ℝ,
      g = h * (diagExp t * unipotent u) * h⁻¹ ∨ g = -(h * (diagExp t * unipotent u) * h⁻¹) := by
  have h₁ : (h⁻¹ * g * h) 1 0 = 0 := by
    have h₂ : ((h⁻¹ * g * h : SL(2, ℝ)) : GL (Fin 2) ℝ) • (OnePoint.infty : OnePoint ℝ) =
        OnePoint.infty := by
      simp only [map_mul, map_inv, mul_smul, hh, hg]
      rw [inv_smul_eq_iff, hh]
    exact OnePoint.smul_infty_eq_self_iff.mp h₂
  obtain ⟨t, u, h₃ | h₃⟩ := exists_eq_diagExp_mul_unipotent h₁
  · refine ⟨t, u, .inl ?_⟩
    rw [← h₃]
    group
  · refine ⟨t, u, .inr ?_⟩
    rw [← neg_mul, ← mul_neg, ← h₃]
    group

/-- A matrix of determinant one and trace at least two in absolute value fixes a point at
infinity. -/
theorem exists_onePoint_smul_eq_self {g : SL(2, ℝ)}
    (hg : 2 ≤ |(g : Matrix (Fin 2) (Fin 2) ℝ).trace|) :
    ∃ c : OnePoint ℝ, (g : GL (Fin 2) ℝ) • c = c := by
  by_cases hc : g 1 0 = 0
  · exact ⟨.infty, OnePoint.smul_infty_eq_self_iff.mpr hc⟩
  · have hs : 0 ≤ (g 0 0 + g 1 1) ^ 2 - 4 := by
      rw [Matrix.trace_fin_two] at hg
      nlinarith [sq_abs (g 0 0 + g 1 1)]
    obtain ⟨x, hx⟩ := exists_quadratic_eq_zero (a := g 1 0) (b := g 1 1 - g 0 0) (c := -g 0 1) hc
      ⟨√((g 0 0 + g 1 1) ^ 2 - 4), by
        rw [Real.mul_self_sqrt hs, discrim]
        linear_combination (-4) * det_eq_one g⟩
    refine ⟨x, GeneralLinearGroup.fixpointPolynomial_aeval_eq_zero_iff.mp ?_⟩
    rw [GeneralLinearGroup.fixpointPolynomial]
    simp
    linear_combination hx

/-! ### Normal form and translation length of hyperbolic elements -/

/-- The trace is invariant under conjugation. -/
theorem trace_coe_conj (h g : SL(2, ℝ)) :
    ((h * g * h⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace =
      (g : Matrix (Fin 2) (Fin 2) ℝ).trace :=
  Matrix.trace_units_conj (h : GL (Fin 2) ℝ) _

/-- The trace of the negative of a matrix. -/
theorem trace_coe_neg (g : SL(2, ℝ)) : ((-g : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace =
    -(g : Matrix (Fin 2) (Fin 2) ℝ).trace := by
  rw [SpecialLinearGroup.coe_neg, Matrix.trace_neg]

/-- The trace of `diagExp t * unipotent u` is `2 * cosh (t / 2)`. -/
theorem trace_diagExp_mul_unipotent (t u : ℝ) :
    ((diagExp t * unipotent u : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace =
      2 * Real.cosh (t / 2) := by
  simp [Matrix.trace_fin_two, Matrix.mul_apply, Real.cosh_eq]
  ring

/-- The trace of `diagExp t` is `2 * cosh (t / 2)`. -/
theorem trace_diagExp (t : ℝ) :
    (diagExp t : Matrix (Fin 2) (Fin 2) ℝ).trace = 2 * Real.cosh (t / 2) := by
  simpa using trace_diagExp_mul_unipotent t 0

/-- If `g = h * (diagExp t * unipotent u) * h⁻¹` up to sign, then `|tr g| = 2 * cosh (t / 2)`. -/
theorem abs_trace_of_eq_conj {g h : SL(2, ℝ)} {t u : ℝ}
    (hg : g = h * (diagExp t * unipotent u) * h⁻¹ ∨ g = -(h * (diagExp t * unipotent u) * h⁻¹)) :
    |(g : Matrix (Fin 2) (Fin 2) ℝ).trace| = 2 * Real.cosh (t / 2) := by
  have hc : 0 ≤ 2 * Real.cosh (t / 2) := by positivity
  rcases hg with rfl | rfl
  · rw [trace_coe_conj, trace_diagExp_mul_unipotent, abs_of_nonneg hc]
  · rw [trace_coe_neg, abs_neg, trace_coe_conj, trace_diagExp_mul_unipotent, abs_of_nonneg hc]

/-- If `g = h * diagExp t * h⁻¹` up to sign, then `|t|` is the translation length of `g`. -/
theorem translationLength_of_eq_conj {g h : SL(2, ℝ)} {t : ℝ}
    (hg : g = h * diagExp t * h⁻¹ ∨ g = -(h * diagExp t * h⁻¹)) : translationLength g = |t| := by
  rcases hg with rfl | rfl <;> simp

/-- If `g = h * diagExp t * h⁻¹` up to sign and `t ≠ 0`, then `geodesic h` is the axis of `g`. -/
theorem axis_of_eq_conj {g h : SL(2, ℝ)} {t : ℝ} (ht : t ≠ 0)
    (hg : g = h * diagExp t * h⁻¹ ∨ g = -(h * diagExp t * h⁻¹)) : axis g = range (geodesic h) := by
  rcases hg with rfl | rfl
  · exact axis_conj_diagExp h ht
  · rw [axis_neg, axis_conj_diagExp h ht]

/-- If `g = h * diagExp t * h⁻¹` up to sign and `t ≠ 0`, then `g` is hyperbolic. -/
theorem isHyperbolic_of_eq_conj {g h : SL(2, ℝ)} {t : ℝ} (ht : t ≠ 0)
    (hg : g = h * diagExp t * h⁻¹ ∨ g = -(h * diagExp t * h⁻¹)) :
    (g : GL (Fin 2) ℝ).IsHyperbolic := by
  rw [isHyperbolic_iff, abs_trace_of_eq_conj (h := h) (t := t) (u := 0) (by simpa using hg)]
  linarith [Real.one_lt_cosh.mpr (div_ne_zero ht two_ne_zero)]

/-- Powers of matrices conjugate to `diagExp t` up to sign. -/
theorem zpow_eq_conj {g h : SL(2, ℝ)} {t : ℝ}
    (hg : g = h * diagExp t * h⁻¹ ∨ g = -(h * diagExp t * h⁻¹)) (k : ℤ) :
    g ^ k = h * diagExp (k * t) * h⁻¹ ∨ g ^ k = -(h * diagExp (k * t) * h⁻¹) := by
  rw [← diagExp_zpow, ← conj_zpow]
  rcases hg with rfl | rfl
  · exact .inl rfl
  · rcases Int.even_or_odd k with hk | hk
    · exact .inl (hk.neg_zpow _)
    · exact .inr (hk.neg_zpow _)

/-- A hyperbolic matrix fixing the point `c` at infinity is, up to sign, conjugate to `diagExp t`
with `t ≠ 0` by a matrix `h` with `h • ∞ = c`. -/
theorem exists_eq_conj_diagExp_of_smul_eq {g : SL(2, ℝ)} (hg : (g : GL (Fin 2) ℝ).IsHyperbolic)
    {c : OnePoint ℝ} (hc : (g : GL (Fin 2) ℝ) • c = c) :
    ∃ (h : SL(2, ℝ)) (t : ℝ), (h : GL (Fin 2) ℝ) • (OnePoint.infty : OnePoint ℝ) = c ∧ t ≠ 0 ∧
      (g = h * diagExp t * h⁻¹ ∨ g = -(h * diagExp t * h⁻¹)) := by
  obtain ⟨h, hh⟩ := exists_smul_infty_eq c
  obtain ⟨t, u, hgt⟩ := exists_eq_conj_of_smul_eq hh hc
  have ht : t ≠ 0 := by
    rintro rfl
    rw [isHyperbolic_iff, abs_trace_of_eq_conj hgt] at hg
    simp at hg
  obtain ⟨v, hv⟩ := diagExp_mul_unipotent_eq_conj ht u
  refine ⟨h * unipotent v, t, ?_, ht, ?_⟩
  · have : ((unipotent v : SL(2, ℝ)) : GL (Fin 2) ℝ) • (OnePoint.infty : OnePoint ℝ) = .infty :=
      OnePoint.smul_infty_eq_self_iff.mpr rfl
    rw [map_mul, mul_smul, this, hh]
  · rw [hv] at hgt
    simpa [mul_assoc] using hgt

/-- **Normal form of hyperbolic elements.** A hyperbolic matrix `g` is, up to sign, conjugate in
`SL(2, ℝ)` to `diagExp ℓ`, where `ℓ` is the translation length of `g`, and `ℓ > 0`. -/
theorem exists_eq_conj_diagExp {g : SL(2, ℝ)} (hg : (g : GL (Fin 2) ℝ).IsHyperbolic) :
    0 < translationLength g ∧ ∃ h : SL(2, ℝ), g = h * diagExp (translationLength g) * h⁻¹ ∨
      g = -(h * diagExp (translationLength g) * h⁻¹) := by
  obtain ⟨c, hc⟩ := exists_onePoint_smul_eq_self (isHyperbolic_iff.mp hg).le
  obtain ⟨h, t, -, ht, hgt⟩ := exists_eq_conj_diagExp_of_smul_eq hg hc
  rw [translationLength_of_eq_conj hgt]
  refine ⟨abs_pos.mpr ht, ?_⟩
  rcases abs_choice t with h₀ | h₀
  · exact ⟨h, by rwa [h₀]⟩
  · -- If `t < 0`, reverse the axis by a half turn.
    have : h * rotationMatrix (Real.pi / 2) * diagExp |t| * (h * rotationMatrix (Real.pi / 2))⁻¹ =
        h * diagExp t * h⁻¹ := by
      rw [h₀, mul_assoc h, rotationMatrix_pi_div_two_mul_diagExp, neg_neg]
      group
    exact ⟨h * rotationMatrix (Real.pi / 2), by rwa [this]⟩

/-- A hyperbolic matrix has positive translation length. -/
theorem translationLength_pos {g : SL(2, ℝ)} (hg : (g : GL (Fin 2) ℝ).IsHyperbolic) :
    0 < translationLength g := (exists_eq_conj_diagExp hg).1

/-- **Trace and translation length.** A hyperbolic matrix `g` with translation length `ℓ` satisfies
`|tr g| = 2 * cosh (ℓ / 2)`. -/
theorem abs_trace_eq_two_mul_cosh {g : SL(2, ℝ)} (hg : (g : GL (Fin 2) ℝ).IsHyperbolic) :
    |(g : Matrix (Fin 2) (Fin 2) ℝ).trace| = 2 * Real.cosh (translationLength g / 2) := by
  obtain ⟨-, h, hgt⟩ := exists_eq_conj_diagExp hg
  exact abs_trace_of_eq_conj (u := 0) (h := h) (by rwa [unipotent_zero, mul_one])

/-- The translation length of a hyperbolic matrix in terms of the trace. -/
theorem translationLength_eq_arcosh {g : SL(2, ℝ)} (hg : (g : GL (Fin 2) ℝ).IsHyperbolic) :
    translationLength g = 2 * Real.arcosh (|(g : Matrix (Fin 2) (Fin 2) ℝ).trace| / 2) := by
  rw [abs_trace_eq_two_mul_cosh hg, mul_div_cancel_left₀ _ two_ne_zero,
    Real.arcosh_cosh (half_pos (translationLength_pos hg)).le, mul_div_cancel₀ _ two_ne_zero]

/-- The axis of a hyperbolic matrix is a geodesic, and the matrix translates this geodesic by its
translation length. -/
theorem exists_axis_eq_range_geodesic {g : SL(2, ℝ)} (hg : (g : GL (Fin 2) ℝ).IsHyperbolic) :
    ∃ h : SL(2, ℝ), axis g = range (geodesic h) ∧
      ∀ s, g • geodesic h s = geodesic h (translationLength g + s) := by
  obtain ⟨hl, h, hgt⟩ := exists_eq_conj_diagExp hg
  refine ⟨h, axis_of_eq_conj hl.ne' hgt, fun s ↦ ?_⟩
  rw [← conj_diagExp_smul_geodesic]
  rcases hgt with hgt | hgt
  · rw [← hgt]
  · rw [← neg_smul_point (h * _ * _), ← hgt]

/-- All points of a geodesic `c` lie on the axis of a hyperbolic matrix exactly when the axis is the
image of `c`. -/
theorem forall_mem_axis_iff {g : SL(2, ℝ)} (hg : (g : GL (Fin 2) ℝ).IsHyperbolic) {c : ℝ → ℍ}
    (hc : Isometry c) : (∀ s, c s ∈ axis g) ↔ axis g = range c := by
  obtain ⟨h, hax, -⟩ := exists_axis_eq_range_geodesic hg
  refine ⟨fun hs ↦ ?_, fun h s ↦ h ▸ mem_range_self s⟩
  rw [hax] at hs ⊢
  exact (range_eq_of_isometry_of_subset hc (isometry_geodesic h) (range_subset_iff.mpr hs)).symm

/-- **Conjugacy of hyperbolic elements.** Two hyperbolic matrices have the same translation length
exactly when they are conjugate in `SL(2, ℝ)` up to sign. -/
theorem translationLength_eq_iff {g₁ g₂ : SL(2, ℝ)} (hg₁ : (g₁ : GL (Fin 2) ℝ).IsHyperbolic)
    (hg₂ : (g₂ : GL (Fin 2) ℝ).IsHyperbolic) : translationLength g₁ = translationLength g₂ ↔
      ∃ h : SL(2, ℝ), g₂ = h * g₁ * h⁻¹ ∨ g₂ = -(h * g₁ * h⁻¹) := by
  constructor
  · intro hl
    obtain ⟨-, h₁, h₁'⟩ := exists_eq_conj_diagExp hg₁
    obtain ⟨-, h₂, h₂'⟩ := exists_eq_conj_diagExp hg₂
    rw [← hl] at h₂'
    set d := diagExp (translationLength g₁)
    have hd : h₂ * d * h₂⁻¹ = h₂ * h₁⁻¹ * (h₁ * d * h₁⁻¹) * (h₂ * h₁⁻¹)⁻¹ := by group
    refine ⟨h₂ * h₁⁻¹, ?_⟩
    rw [hd] at h₂'
    rcases h₁' with h | h
    · rwa [← h] at h₂'
    · rw [← neg_eq_iff_eq_neg.mpr h, mul_neg, neg_mul, neg_neg] at h₂'
      exact h₂'.symm
  · rintro ⟨h, rfl | rfl⟩ <;> simp

/-- The axis of a hyperbolic matrix contains the point `i` exactly when the matrix is symmetric. -/
theorem I_mem_axis_iff {g : SL(2, ℝ)} (hg : (g : GL (Fin 2) ℝ).IsHyperbolic) :
    I ∈ axis g ↔ g 0 1 = g 1 0 := by
  have ht := congrArg (· ^ 2) (abs_trace_eq_two_mul_cosh hg)
  have hl : Real.cosh (translationLength g) = 2 * Real.cosh (translationLength g / 2) ^ 2 - 1 := by
    rw [← mul_div_cancel₀ (translationLength g) (two_ne_zero' ℝ), Real.cosh_two_mul, Real.sinh_sq]
    ring_nf
  simp only [sq_abs, Matrix.trace_fin_two, mul_pow] at ht
  have hi := two_mul_cosh_dist_I_smul_I g
  have hd := det_eq_one g
  rw [mem_axis, ← Real.cosh_injOn.eq_iff (mem_Ici.mpr dist_nonneg)
    (mem_Ici.mpr (translationLength_nonneg g)), hl, ← sub_eq_zero (a := g 0 1),
    ← sq_eq_zero_iff (a := g 0 1 - g 1 0)]
  constructor <;> intro h <;> linarith

/-! ### Displacement of powers -/

/-- The translation length of `g ^ k` is `|k|` times the translation length of `g`. -/
theorem translationLength_zpow {g : SL(2, ℝ)} (hg : (g : GL (Fin 2) ℝ).IsHyperbolic) (k : ℤ) :
    translationLength (g ^ k) = |(k : ℝ)| * translationLength g := by
  obtain ⟨hl, h, hgt⟩ := exists_eq_conj_diagExp hg
  rw [translationLength_of_eq_conj (zpow_eq_conj hgt k), abs_mul, abs_of_pos hl]

/-- All nontrivial powers of a hyperbolic matrix have the same axis. -/
theorem axis_zpow {g : SL(2, ℝ)} (hg : (g : GL (Fin 2) ℝ).IsHyperbolic) {k : ℤ} (hk : k ≠ 0) :
    axis (g ^ k) = axis g := by
  obtain ⟨hl, h, hgt⟩ := exists_eq_conj_diagExp hg
  rw [axis_of_eq_conj hl.ne' hgt,
    axis_of_eq_conj (mul_ne_zero (Int.cast_ne_zero.mpr hk) hl.ne') (zpow_eq_conj hgt k)]

/-- **Minimal displacement.** The power `g ^ k` of a hyperbolic matrix with translation length `ℓ`
moves every point of the hyperbolic plane by at least `|k| * ℓ`. -/
theorem abs_mul_translationLength_le {g : SL(2, ℝ)} (hg : (g : GL (Fin 2) ℝ).IsHyperbolic) (k : ℤ)
    (z : ℍ) : |(k : ℝ)| * translationLength g ≤ dist z (g ^ k • z) := by
  rw [← translationLength_zpow hg]
  exact translationLength_le _ _

/-- **Equality in the displacement bound.** For `k ≠ 0` the power `g ^ k` of a hyperbolic matrix
with translation length `ℓ` moves a point by exactly `|k| * ℓ` if and only if the point lies on the
axis of `g`. -/
theorem dist_zpow_smul_eq_iff {g : SL(2, ℝ)} (hg : (g : GL (Fin 2) ℝ).IsHyperbolic) {k : ℤ}
    (hk : k ≠ 0) (z : ℍ) :
    dist z (g ^ k • z) = |(k : ℝ)| * translationLength g ↔ z ∈ axis g := by
  rw [← translationLength_zpow hg, ← axis_zpow hg hk, mem_axis]

/-! ### Elements which are not hyperbolic -/

/-- The translation length of a unipotent matrix is zero: far up in the upper half-plane a
horizontal translation moves points by a small distance. -/
theorem translationLength_unipotent (u : ℝ) : translationLength (unipotent u) = 0 := by
  refine (translationLength_nonneg _).antisymm' (le_of_not_gt fun hl ↦ ?_)
  set l := translationLength (unipotent u)
  let z : ℍ := ⟨((|u| + 1) / l : ℝ) * Complex.I, by simp; positivity⟩
  have hz : z.im = (|u| + 1) / l := by simp [z, ← coe_im]
  have him : (unipotent u • z).im = z.im := by
    rw [← coe_im, coe_unipotent_smul, Complex.add_im, Complex.ofReal_im, add_zero, coe_im]
  have h := (translationLength_le (unipotent u) z).trans (dist_le_dist_coe_div_sqrt _ _)
  rw [him, Real.sqrt_mul_self z.im_pos.le, coe_unipotent_smul, dist_self_add_right,
    Complex.norm_real, Real.norm_eq_abs, hz, le_div_iff₀ (by positivity),
    mul_div_cancel₀ _ hl.ne'] at h
  linarith

/-- A matrix in `SL(2, ℝ)` is hyperbolic exactly when its translation length is positive. -/
theorem isHyperbolic_iff_translationLength_pos {g : SL(2, ℝ)} :
    (g : GL (Fin 2) ℝ).IsHyperbolic ↔ 0 < translationLength g := by
  refine ⟨translationLength_pos, fun hl ↦ ?_⟩
  by_contra hg
  apply hl.ne'
  rw [isHyperbolic_iff, not_lt] at hg
  rcases hg.lt_or_eq with hg | hg
  · -- An elliptic matrix has a fixed point.
    have he : (g : GL (Fin 2) ℝ).IsElliptic := by
      change (g : Matrix (Fin 2) (Fin 2) ℝ).discr < 0
      rw [Matrix.discr_fin_two, g.det_coe, mul_one, sub_neg, show (4 : ℝ) = 2 ^ 2 by norm_num,
        sq_lt_sq, abs_two]
      exact hg
    have hz := (gl_smul_eq_self_iff_eq_fixedPt (g := g) (by simp) he).mpr rfl
    refine (translationLength_nonneg g).antisymm' ?_
    have := translationLength_le g (fixedPt g he)
    rwa [← toGL_smul, hz, dist_self] at this
  · -- A matrix with trace `2` or `-2` is unipotent up to sign and conjugation.
    obtain ⟨c, hc⟩ := exists_onePoint_smul_eq_self hg.ge
    obtain ⟨h, hh⟩ := exists_smul_infty_eq c
    obtain ⟨t, u, hgt⟩ := exists_eq_conj_of_smul_eq hh hc
    have ht : t = 0 := by
      have h₁ := abs_trace_of_eq_conj hgt
      rw [hg] at h₁
      by_contra ht
      linarith [Real.one_lt_cosh.mpr (div_ne_zero ht two_ne_zero)]
    subst ht
    rcases hgt with rfl | rfl <;> simp [translationLength_unipotent]

/-- If `g` is not hyperbolic, then its axis is the set of its fixed points in the hyperbolic
plane. -/
theorem mem_axis_iff_of_not_isHyperbolic {g : SL(2, ℝ)} (hg : ¬(g : GL (Fin 2) ℝ).IsHyperbolic)
    {z : ℍ} : z ∈ axis g ↔ g • z = z := by
  rw [isHyperbolic_iff_translationLength_pos, not_lt] at hg
  rw [mem_axis, hg.antisymm (translationLength_nonneg g), dist_eq_zero, eq_comm]

/-- The axis of a parabolic matrix is empty: it has no fixed point in the hyperbolic plane. -/
theorem axis_eq_empty_of_isParabolic {g : SL(2, ℝ)} (hg : (g : GL (Fin 2) ℝ).IsParabolic) :
    axis g = ∅ := by
  have hd : (g : GL (Fin 2) ℝ).val.discr = 0 := hg.2
  refine eq_empty_of_forall_notMem fun z hz ↦ ?_
  rw [mem_axis_iff_of_not_isHyperbolic fun h ↦ ne_of_gt h hd] at hz
  have hc : (g : GL (Fin 2) ℝ) ∉ Subgroup.center _ := by
    rw [GeneralLinearGroup.mem_center_iff_val_mem_range_scalar]
    exact hg.1
  exact ne_of_lt (isElliptic_of_exists_smul_eq_self (by simp) hc ⟨z, hz⟩) hd

/-- The axis of an elliptic matrix consists of its fixed point in the hyperbolic plane. -/
theorem axis_eq_singleton_of_isElliptic {g : SL(2, ℝ)} (hg : (g : GL (Fin 2) ℝ).IsElliptic) :
    axis g = {fixedPt g hg} := by
  ext z
  rw [mem_axis_iff_of_not_isHyperbolic fun h ↦ lt_asymm h hg, mem_singleton_iff, ← toGL_smul]
  exact gl_smul_eq_self_iff_eq_fixedPt (by simp) hg

/-- The axis of the identity is the whole plane. By `axis_neg` the same holds for `-1`. -/
@[simp]
theorem axis_one : axis 1 = univ := by
  ext z
  simpa [mem_axis] using (translationLength_diagExp 0).symm

end GeodesicFlowSL2
