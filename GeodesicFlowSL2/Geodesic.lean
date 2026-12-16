/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import GeodesicFlowSL2.UnitTangent
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Dynamics.Flow

/-! # Geodesics and the geodesic flow of the hyperbolic plane

Let `diagExp t` be the diagonal matrix with entries `exp (t / 2)` and `exp (-t / 2)`.

* `geodesic g t = (g * diagExp t) • i` is an isometric embedding `ℝ → ℍ`, and its derivative at
  time `t` is the vector of `frame (g * diagExp t)`.
* Every isometric embedding `ℝ → ℍ` is `geodesic g` for some `g : SL(2, ℝ)`. Through two different
  points there is exactly one geodesic (`existsUnique_isometry_of_ne`).
* `geodesicFlow` is the flow on unit tangent vectors with `geodesicFlow t (frame g) =
  frame (g * diagExp t)`. For every unit tangent vector `v`, the curve `t ↦ geodesicFlow t v` is
  the curve of unit tangent vectors of the unique isometric embedding `ℝ → ℍ` with initial
  velocity `v`.
-/
@[expose] public section
noncomputable section
namespace GeodesicFlowSL2
open Function Matrix Set Topology UpperHalfPlane
open scoped MatrixGroups

/-! ### The diagonal one-parameter subgroup -/

/-- The diagonal matrix with entries `exp (t / 2)` and `exp (-t / 2)`. -/
def diagExp (t : ℝ) : SL(2, ℝ) :=
  ⟨!![Real.exp (t / 2), 0; 0, Real.exp (-(t / 2))], by
    rw [Matrix.det_fin_two_of, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_zero, sub_zero]⟩

/-- The upper left entry of `diagExp t`. -/
@[simp] theorem diagExp_zero_zero (t : ℝ) : diagExp t 0 0 = Real.exp (t / 2) := rfl

/-- The upper right entry of `diagExp t`. -/
@[simp] theorem diagExp_zero_one (t : ℝ) : diagExp t 0 1 = 0 := rfl

/-- The lower left entry of `diagExp t`. -/
@[simp] theorem diagExp_one_zero (t : ℝ) : diagExp t 1 0 = 0 := rfl

/-- The lower right entry of `diagExp t`. -/
@[simp] theorem diagExp_one_one (t : ℝ) : diagExp t 1 1 = Real.exp (-(t / 2)) := rfl

/-- The matrices `diagExp t` form a one-parameter subgroup. -/
theorem diagExp_add (s t : ℝ) : diagExp (s + t) = diagExp s * diagExp t := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, add_div, Real.exp_add, mul_comm]

/-- The one-parameter subgroup `diagExp` starts at the identity. -/
@[simp]
theorem diagExp_zero : diagExp 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The inverse of `diagExp t` is `diagExp (-t)`. -/
theorem diagExp_neg (t : ℝ) : diagExp (-t) = (diagExp t)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← diagExp_add, neg_add_cancel, diagExp_zero]

/-- The matrices `diagExp s` and `diagExp t` commute. -/
theorem diagExp_comm (s t : ℝ) : diagExp s * diagExp t = diagExp t * diagExp s := by
  rw [← diagExp_add, add_comm, diagExp_add]

/-- The matrix `diagExp t` determines `t`. -/
theorem diagExp_injective : Injective diagExp := fun s t h ↦ by
  have h₁ : Real.exp (s / 2) = Real.exp (t / 2) := congrArg (fun m : SL(2, ℝ) ↦ m 0 0) h
  linarith [Real.exp_injective h₁]

/-- The diagonal entries of `diagExp s` and `diagExp t` are positive, so `diagExp s` is not the
negative of `diagExp t`. -/
theorem diagExp_ne_neg_diagExp (s t : ℝ) : diagExp s ≠ -diagExp t := fun h ↦ by
  have h₁ : Real.exp (s / 2) = -Real.exp (t / 2) := by
    simpa using congrArg (fun m : SL(2, ℝ) ↦ m 0 0) h
  linarith [Real.exp_pos (s / 2), Real.exp_pos (t / 2)]

/-- Integral powers of `diagExp t`. -/
theorem diagExp_zpow (t : ℝ) (n : ℤ) : diagExp t ^ n = diagExp (n * t) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [_root_.zpow_add_one, ih, ← diagExp_add, Int.cast_add, Int.cast_one, add_one_mul]
  | pred n ih =>
    rw [_root_.zpow_sub_one, ih, ← diagExp_neg, ← diagExp_add, Int.cast_sub, Int.cast_one,
      sub_one_mul, ← sub_eq_add_neg]

/-- The one-parameter subgroup `diagExp` is continuous. -/
@[fun_prop]
theorem continuous_diagExp : Continuous diagExp := by
  apply continuous_SL2R <;> simp <;> fun_prop

/-- `diagExp t` acts on the upper half-plane as multiplication by `exp t`. -/
theorem coe_diagExp_smul (t : ℝ) (z : ℍ) : (↑(diagExp t • z) : ℂ) = Real.exp t * z := by
  rw [coe_smul_eq, num_eq, denom_eq, diagExp_zero_zero, diagExp_zero_one, diagExp_one_zero,
    diagExp_one_one, Complex.ofReal_zero, add_zero, zero_mul, zero_add, Real.exp_neg,
    Complex.ofReal_inv, div_inv_eq_mul, mul_right_comm, ← Complex.ofReal_mul, ← Real.exp_add,
    add_halves]

/-- The real part of `diagExp t • z`. -/
theorem re_diagExp_smul (t : ℝ) (z : ℍ) : (diagExp t • z).re = Real.exp t * z.re := by
  rw [← coe_re, coe_diagExp_smul, Complex.re_ofReal_mul, coe_re]

/-- The imaginary part of `diagExp t • z`. -/
theorem im_diagExp_smul (t : ℝ) (z : ℍ) : (diagExp t • z).im = Real.exp t * z.im := by
  rw [← coe_im, coe_diagExp_smul, Complex.im_ofReal_mul, coe_im]

/-- The points `diagExp t • i = exp t * i` describe the vertical line at unit speed. -/
theorem dist_diagExp_smul_I (s t : ℝ) : dist (diagExp s • I) (diagExp t • I) = |s - t| := by
  rw [dist_of_re_eq (by simp [re_diagExp_smul]), im_diagExp_smul, im_diagExp_smul, I_im, mul_one,
    mul_one, Real.log_exp, Real.log_exp, Real.dist_eq]

/-- The distance of `i` and `g • i` is determined by the sum of the squares of the entries of
`g`. -/
theorem two_mul_cosh_dist_I_smul_I (g : SL(2, ℝ)) : 2 * Real.cosh (dist I (g • I)) =
    g 0 0 ^ 2 + g 0 1 ^ 2 + g 1 0 ^ 2 + g 1 1 ^ 2 := by
  have hn : Complex.normSq (denom g I) = g 1 0 ^ 2 + g 1 1 ^ 2 := by
    simp [denom_eq, Complex.normSq_apply]
    ring
  have hN : 0 < g 1 0 ^ 2 + g 1 1 ^ 2 := hn ▸ Complex.normSq_pos.mpr (denom_ne_zero g I)
  have hr : (g • I).re = (g 0 0 * g 1 0 + g 0 1 * g 1 1) / (g 1 0 ^ 2 + g 1 1 ^ 2) := by
    rw [← coe_re, coe_smul_eq, Complex.div_re, hn, ← add_div]
    simp [num_eq, denom_eq]
    ring
  have hi : (g • I).im = 1 / (g 1 0 ^ 2 + g 1 1 ^ 2) := by
    rw [im_smul_eq, ← Complex.normSq_eq_norm_sq, hn, I_im]
  rw [cosh_dist', hr, hi, I_re, I_im]
  field_simp
  linear_combination (-(g 0 0 * g 1 1 - g 0 1 * g 1 0) - 1) * det_eq_one g

/-! ### Geodesics -/

/-- The geodesic through `g • i` in the direction of `frame g`. -/
def geodesic (g : SL(2, ℝ)) (t : ℝ) : ℍ := (g * diagExp t) • I

/-- `geodesic g` is the image under `g` of the vertical line `t ↦ diagExp t • i`. -/
theorem geodesic_eq_smul (g : SL(2, ℝ)) (t : ℝ) : geodesic g t = g • diagExp t • I :=
  mul_smul _ _ _

/-- The initial point of `geodesic g`. -/
@[simp]
theorem geodesic_zero (g : SL(2, ℝ)) : geodesic g 0 = g • I := by simp [geodesic]

/-- The isometry `g` maps `geodesic h` to `geodesic (g * h)`. -/
theorem geodesic_mul (g h : SL(2, ℝ)) (t : ℝ) : geodesic (g * h) t = g • geodesic h t := by
  rw [geodesic, geodesic, mul_assoc, mul_smul]

/-- Right multiplication by `diagExp s` shifts the time parameter. -/
theorem geodesic_mul_diagExp (g : SL(2, ℝ)) (s t : ℝ) :
    geodesic (g * diagExp s) t = geodesic g (s + t) := by
  rw [geodesic, geodesic, diagExp_add, mul_assoc]

/-- The distance of two points of a geodesic is the difference of their times. -/
theorem dist_geodesic (g : SL(2, ℝ)) (s t : ℝ) : dist (geodesic g s) (geodesic g t) = |s - t| := by
  rw [geodesic_eq_smul, geodesic_eq_smul, dist_smul, dist_diagExp_smul_I]

/-- The curve `t ↦ g • diagExp t • i` is an isometric embedding of the real line in the hyperbolic
plane: a geodesic with unit speed. -/
theorem isometry_geodesic (g : SL(2, ℝ)) : Isometry (geodesic g) :=
  .of_dist_eq fun s t ↦ by rw [dist_geodesic, Real.dist_eq]

/-- The unit tangent vector of `geodesic g` at time `t` is `frame (g * diagExp t)`. -/
theorem hasDerivAt_geodesic (g : SL(2, ℝ)) (t : ℝ) :
    HasDerivAt (fun s ↦ (geodesic g s : ℂ)) (frame (g * diagExp t)).vector t := by
  have h₀ : HasDerivAt (fun s ↦ (↑(diagExp s • I) : ℂ)) (Complex.I) 0 := by
    simp only [coe_diagExp_smul]
    simpa using (Real.hasDerivAt_exp 0).ofReal_comp.mul_const ((I : ℍ) : ℂ)
  have h₁ : HasDerivAt (fun s ↦ (↑(diagExp (s - t) • I) : ℂ)) Complex.I t := by
    simpa [Function.comp_def] using
      h₀.scomp_of_eq t ((hasDerivAt_id t).sub_const t) (sub_self t).symm
  have h₂ := hasDerivAt_smul h₁ (g * diagExp t)
  have h₃ (s : ℝ) : (g * diagExp t) • diagExp (s - t) • I = geodesic g s := by
    rw [← geodesic_eq_smul, geodesic_mul_diagExp, add_sub_cancel]
  simp only [h₃, sub_self, diagExp_zero, one_smul] at h₂
  exact h₂

/-! ### The geodesic flow on unit tangent vectors -/

/-- The flow `g ↦ g * diagExp t` on `SL(2, ℝ)`. -/
def rightDiagonalFlow : Flow ℝ SL(2, ℝ) where
  toFun t g := g * diagExp t
  cont' := by
    change Continuous fun p : ℝ × SL(2, ℝ) ↦ p.2 * diagExp p.1
    fun_prop
  map_add' s t g := by rw [add_comm, diagExp_add, mul_assoc]
  map_zero' g := by rw [diagExp_zero, mul_one]

/-- The flow `rightDiagonalFlow` is right multiplication by `diagExp t`. -/
@[simp]
theorem rightDiagonalFlow_apply (t : ℝ) (g : SL(2, ℝ)) : rightDiagonalFlow t g = g * diagExp t :=
  rfl

/-- Right multiplication by `diagExp t` descends to unit tangent vectors, since two matrices with
the same frame differ by a sign. -/
theorem frame_surjInv_mul (g : SL(2, ℝ)) (t : ℝ) :
    frame (surjInv frame_surjective (frame g) * diagExp t) = frame (g * diagExp t) := by
  rcases frame_eq_frame_iff.mp (surjInv_eq frame_surjective (frame g)) with h | h
  · rw [h]
  · rw [h, neg_mul, frame_neg]

/-- The geodesic flow of the hyperbolic plane on unit tangent vectors. It is characterized by
`geodesicFlow_frame` in terms of matrices, and by `existsUnique_isometry` in terms of geodesics. -/
def geodesicFlow : Flow ℝ UnitTangent where
  toFun t v := frame (surjInv frame_surjective v * diagExp t)
  cont' := by
    have hq : IsQuotientMap (Prod.map (id : ℝ → ℝ) frame) :=
      (isProperMap_id.prodMap isProperMap_frame).isClosedMap.isQuotientMap
        (continuous_id.prodMap continuous_frame) (surjective_id.prodMap frame_surjective)
    rw [hq.continuous_iff]
    have h : Continuous fun p : ℝ × SL(2, ℝ) ↦ frame (p.2 * diagExp p.1) := by fun_prop
    exact h.congr fun p ↦ (frame_surjInv_mul p.2 p.1).symm
  map_add' s t v := by
    rw [frame_surjInv_mul, add_comm, diagExp_add, mul_assoc]
  map_zero' v := by
    rw [diagExp_zero, mul_one]
    exact surjInv_eq frame_surjective v

/-- In terms of matrices, the geodesic flow is right multiplication by `diagExp t`. -/
@[simp]
theorem geodesicFlow_frame (t : ℝ) (g : SL(2, ℝ)) :
    geodesicFlow t (frame g) = frame (g * diagExp t) :=
  frame_surjInv_mul g t

/-- The geodesic flow commutes with the isometries in `SL(2, ℝ)`. -/
theorem geodesicFlow_smul (t : ℝ) (g : SL(2, ℝ)) (v : UnitTangent) :
    geodesicFlow t (g • v) = g • geodesicFlow t v := by
  obtain ⟨h, rfl⟩ := frame_surjective v
  rw [← frame_mul, geodesicFlow_frame, geodesicFlow_frame, mul_assoc, frame_mul]

/-- The base points along an orbit of the geodesic flow form a geodesic. -/
theorem geodesicFlow_frame_point (t : ℝ) (g : SL(2, ℝ)) :
    (geodesicFlow t (frame g)).point = geodesic g t := by
  rw [geodesicFlow_frame, frame_point, geodesic]

/-! ### All isometric embeddings of the line -/

/-- A point of the hyperbolic plane with the distances of `exp t * i` from `i` and `exp d * i`,
where `d > 0`, is equal to `exp t * i`. -/
theorem eq_diagExp_smul_I_of_dist {z : ℍ} {t d : ℝ} (hd : 0 < d) (h₀ : dist z I = |t|)
    (h₁ : dist z (diagExp d • I) = |t - d|) : z = diagExp t • I := by
  have e₀ := cosh_dist' z I
  have e₁ := cosh_dist' z (diagExp d • I)
  have hy := z.im_pos
  have hE : 1 < Real.exp d := Real.one_lt_exp_iff.mpr hd
  have hT := Real.exp_pos t
  rw [h₀, Real.cosh_abs, I_re, I_im, sub_zero, Real.cosh_eq, Real.exp_neg,
    eq_div_iff (by positivity)] at e₀
  rw [h₁, Real.cosh_abs, re_diagExp_smul, im_diagExp_smul, I_re, I_im, mul_zero, sub_zero, mul_one,
    Real.cosh_eq, Real.exp_neg, Real.exp_sub, eq_div_iff (by positivity)] at e₁
  field_simp at e₀ e₁
  have him : z.im = Real.exp t := by
    have h : (Real.exp d ^ 2 - 1) * (z.im - Real.exp t) = 0 := by linear_combination e₁ - e₀
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (by nlinarith))
  have hre : z.re = 0 := by
    rw [him] at e₀
    have h : Real.exp t * z.re ^ 2 = 0 := by linear_combination -e₀
    exact pow_eq_zero_iff two_ne_zero |>.mp ((mul_eq_zero.mp h).resolve_left hT.ne')
  apply ext_re_im
  · rw [hre, re_diagExp_smul, I_re, mul_zero]
  · rw [him, im_diagExp_smul, I_im, mul_one]

/-- The rotation about `i` with matrix `!![cos θ, -sin θ; sin θ, cos θ]`. -/
def rotationMatrix (θ : ℝ) : SL(2, ℝ) :=
  ⟨!![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ], by
    rw [Matrix.det_fin_two_of, neg_mul, sub_neg_eq_add, ← sq, ← sq, Real.cos_sq_add_sin_sq]⟩

/-- The upper left entry of `rotation θ`. -/
@[simp] theorem rotationMatrix_zero_zero (θ : ℝ) : rotationMatrix θ 0 0 = Real.cos θ := rfl

/-- The upper right entry of `rotation θ`. -/
@[simp] theorem rotationMatrix_zero_one (θ : ℝ) : rotationMatrix θ 0 1 = -Real.sin θ := rfl

/-- The lower left entry of `rotation θ`. -/
@[simp] theorem rotationMatrix_one_zero (θ : ℝ) : rotationMatrix θ 1 0 = Real.sin θ := rfl

/-- The lower right entry of `rotation θ`. -/
@[simp] theorem rotationMatrix_one_one (θ : ℝ) : rotationMatrix θ 1 1 = Real.cos θ := rfl

/-- Rotation matrices depend continuously on the angle. -/
@[fun_prop]
theorem continuous_rotationMatrix : Continuous rotationMatrix := by
  apply continuous_SL2R <;> simp <;> fun_prop

/-- The rotation with angle zero is the identity. -/
@[simp]
theorem rotationMatrix_zero : rotationMatrix 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Rotations fix `i`. -/
theorem rotationMatrix_smul_I (θ : ℝ) : rotationMatrix θ • I = I :=
  (gl_smul_I_eq_I_iff_of_pos (by simp)).mpr ⟨rfl, rfl⟩

/-- The half turn about `i` reverses the vertical geodesic. -/
theorem rotationMatrix_pi_div_two_mul_diagExp (t : ℝ) :
    rotationMatrix (Real.pi / 2) * diagExp t = diagExp (-t) * rotationMatrix (Real.pi / 2) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, neg_div]

/-- Every point can be moved to the imaginary axis by a rotation about `i`. -/
theorem exists_rotationMatrix_smul_re_eq_zero (z : ℍ) : ∃ θ, (rotationMatrix θ • z).re = 0 := by
  -- The real parts of `z` and of its image `-1 / z` under the half turn have opposite signs.
  have hc : Continuous fun θ ↦ (rotationMatrix θ • z).re := by fun_prop
  have h₁ : (rotationMatrix (Real.pi / 2) • z).re = -z.re / Complex.normSq z := by
    rw [← coe_re, coe_smul_eq, num_eq, denom_eq]
    simp [Complex.div_re]
  have h : (0 : ℝ) ∈ uIcc (rotationMatrix 0 • z).re (rotationMatrix (Real.pi / 2) • z).re := by
    rw [rotationMatrix_zero, one_smul, h₁, mem_uIcc]
    have hn := z.normSq_pos
    rcases le_total z.re 0 with hz | hz
    · exact .inl ⟨hz, div_nonneg (neg_nonneg.mpr hz) hn.le⟩
    · exact .inr ⟨div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) hn.le, hz⟩
  obtain ⟨θ, -, hθ⟩ := intermediate_value_uIcc hc.continuousOn h
  exact ⟨θ, hθ⟩

/-- **Two-point homogeneity.** Any two points can be moved to `i` and to the point above `i` at the
same distance. -/
theorem exists_smul_I_eq_and_geodesic_dist_eq (p q : ℍ) :
    ∃ g : SL(2, ℝ), geodesic g 0 = p ∧ geodesic g (dist p q) = q := by
  set h := toSL2R p
  have hp : h • I = p := toSL2R_smul_I p
  obtain ⟨θ, hθ⟩ := exists_rotationMatrix_smul_re_eq_zero (h⁻¹ • q)
  set s := Real.log (rotationMatrix θ • h⁻¹ • q).im
  have hw : rotationMatrix θ • h⁻¹ • q = diagExp s • I := by
    apply ext_re_im
    · rw [hθ, re_diagExp_smul, I_re, mul_zero]
    · rw [im_diagExp_smul, I_im, mul_one, Real.exp_log (im_pos _)]
  have hq : (h * (rotationMatrix θ)⁻¹) • diagExp s • I = q := by
    rw [← hw, mul_smul, inv_smul_smul, smul_inv_smul]
  have hp' : (h * (rotationMatrix θ)⁻¹) • I = p := by
    rw [mul_smul, inv_smul_eq_iff.mpr (rotationMatrix_smul_I θ).symm, hp]
  have hd : dist p q = |s| := by
    rw [← hp', ← hq, dist_smul]
    simpa using dist_diagExp_smul_I 0 s
  rcases le_total 0 s with hs | hs
  · refine ⟨h * (rotationMatrix θ)⁻¹, ?_, ?_⟩
    · rw [geodesic_zero, hp']
    · rw [hd, abs_of_nonneg hs, geodesic_eq_smul, hq]
  · refine ⟨h * (rotationMatrix θ)⁻¹ * rotationMatrix (Real.pi / 2), ?_, ?_⟩
    · rw [geodesic_zero, mul_smul, rotationMatrix_smul_I, hp']
    · rw [hd, abs_of_nonpos hs, geodesic, mul_assoc, rotationMatrix_pi_div_two_mul_diagExp, neg_neg,
        ← mul_assoc, mul_smul, rotationMatrix_smul_I, mul_smul, hq]

/-- An isometric embedding of the real line which agrees with `geodesic g` at the times `0` and
`d > 0` is equal to `geodesic g`. -/
theorem eq_geodesic_of_eq {c : ℝ → ℍ} (hc : Isometry c) {g : SL(2, ℝ)} {d : ℝ} (hd : 0 < d)
    (h₀ : geodesic g 0 = c 0) (h₁ : geodesic g d = c d) : c = geodesic g := by
  funext t
  rw [geodesic_eq_smul, ← inv_smul_eq_iff]
  apply eq_diagExp_smul_I_of_dist hd
  · rw [← dist_smul g, smul_inv_smul, ← geodesic_zero, h₀, hc.dist_eq, Real.dist_eq, sub_zero]
  · rw [← dist_smul g, smul_inv_smul, ← geodesic_eq_smul, h₁, hc.dist_eq, Real.dist_eq]

/-- Every isometric embedding of the real line in the hyperbolic plane is `geodesic g` for some
`g : SL(2, ℝ)`. -/
theorem exists_eq_geodesic {c : ℝ → ℍ} (hc : Isometry c) : ∃ g : SL(2, ℝ), c = geodesic g := by
  obtain ⟨g, h₀, h₁⟩ := exists_smul_I_eq_and_geodesic_dist_eq (c 0) (c 1)
  rw [hc.dist_eq, dist_zero_left, norm_one] at h₁
  exact ⟨g, eq_geodesic_of_eq hc one_pos h₀ h₁⟩

/-- **The geodesic through two points.** For two different points `p` and `q` of the hyperbolic
plane there is exactly one isometric embedding of the real line which is at `p` at time `0` and at
`q` at time `dist p q`. -/
theorem existsUnique_isometry_of_ne {p q : ℍ} (hpq : p ≠ q) :
    ∃! c : ℝ → ℍ, Isometry c ∧ c 0 = p ∧ c (dist p q) = q := by
  obtain ⟨g, h₀, h₁⟩ := exists_smul_I_eq_and_geodesic_dist_eq p q
  exact ⟨geodesic g, ⟨isometry_geodesic g, h₀, h₁⟩, fun c ⟨hc, hc₀, hc₁⟩ ↦
    eq_geodesic_of_eq hc (dist_pos.mpr hpq) (h₀.trans hc₀.symm) (h₁.trans hc₁.symm)⟩

/-- If the image of an isometric embedding of the real line in a metric space is contained in the
image of another one, then both images are equal. -/
theorem range_eq_of_isometry_of_subset {X : Type*} [MetricSpace X] {c c' : ℝ → X} (hc : Isometry c)
    (hc' : Isometry c') (h : range c ⊆ range c') : range c = range c' := by
  -- The change of parameter `φ` is an isometry of `ℝ`, so it maps `s` to `φ 0 + s` or `φ 0 - s`.
  choose φ hφ using fun s ↦ h (mem_range_self s)
  have hd (s t : ℝ) : |φ s - φ t| = |s - t| := by
    rw [← Real.dist_eq, ← Real.dist_eq, ← hc'.dist_eq, hφ, hφ, hc.dist_eq]
  refine h.antisymm ?_
  rintro _ ⟨r, rfl⟩
  suffices φ (r - φ 0) = r ∨ φ (φ 0 - r) = r by
    rcases this with h | h
    · exact ⟨_, (hφ _).symm.trans (congrArg c' h)⟩
    · exact ⟨_, (hφ _).symm.trans (congrArg c' h)⟩
  have h₁ := hd (r - φ 0) 0
  have h₂ := hd (φ 0 - r) 0
  have h₃ := hd (r - φ 0) (φ 0 - r)
  grind

/-- A geodesic determines its matrix up to sign. -/
theorem geodesic_eq_geodesic_iff {g h : SL(2, ℝ)} : geodesic g = geodesic h ↔ g = h ∨ g = -h := by
  rw [← frame_eq_frame_iff]
  constructor
  · intro hgh
    ext
    · simpa using congrArg UpperHalfPlane.coe (congrFun hgh 0)
    · have h₁ := hasDerivAt_geodesic g 0
      rw [hgh] at h₁
      simpa using h₁.unique (hasDerivAt_geodesic h 0)
  · intro hgh
    ext t
    rw [← geodesicFlow_frame_point, hgh, geodesicFlow_frame_point]

/-- **Characterization of the geodesic flow.** For every unit tangent vector `v` there is exactly
one isometric embedding `c : ℝ → ℍ` with initial point and initial velocity given by `v`. It
consists of the base points of `geodesicFlow t v`, and its velocity at time `t` is the vector of
`geodesicFlow t v`. -/
theorem existsUnique_isometry (v : UnitTangent) :
    (∃! c : ℝ → ℍ, Isometry c ∧ c 0 = v.point ∧ HasDerivAt (fun t ↦ (c t : ℂ)) v.vector 0) ∧
      ∀ c : ℝ → ℍ, Isometry c → c 0 = v.point → HasDerivAt (fun t ↦ (c t : ℂ)) v.vector 0 →
        ∀ t, c t = (geodesicFlow t v).point ∧
          HasDerivAt (fun s ↦ (c s : ℂ)) (geodesicFlow t v).vector t := by
  obtain ⟨g, rfl⟩ := frame_surjective v
  have key {c : ℝ → ℍ} (hc : Isometry c) (h₀ : c 0 = (frame g).point)
      (h₁ : HasDerivAt (fun t ↦ (c t : ℂ)) (frame g).vector 0) : c = geodesic g := by
    obtain ⟨h, rfl⟩ := exists_eq_geodesic hc
    rw [geodesic_eq_geodesic_iff, ← frame_eq_frame_iff]
    ext
    · simpa using congrArg UpperHalfPlane.coe h₀
    · simpa using (hasDerivAt_geodesic h 0).unique h₁
  refine ⟨⟨geodesic g, ⟨isometry_geodesic g, by simp, ?_⟩, fun c hc ↦ key hc.1 hc.2.1 hc.2.2⟩, ?_⟩
  · simpa using hasDerivAt_geodesic g 0
  · intro c hc h₀ h₁ t
    rw [key hc h₀ h₁, geodesicFlow_frame_point, geodesicFlow_frame]
    exact ⟨rfl, hasDerivAt_geodesic g t⟩

/-- The base points along an orbit of the geodesic flow form an isometric embedding of the real
line. -/
theorem isometry_geodesicFlow_point (v : UnitTangent) :
    Isometry fun t ↦ (geodesicFlow t v).point := by
  obtain ⟨g, rfl⟩ := frame_surjective v
  simpa only [geodesicFlow_frame_point] using isometry_geodesic g

/-- On the space of all unit tangent vectors of the hyperbolic plane, time embeds the real line as a
closed subset onto each orbit of the geodesic flow. In particular the flow has no periodic orbit. -/
theorem isClosedEmbedding_geodesicFlow (v : UnitTangent) :
    IsClosedEmbedding fun t ↦ geodesicFlow t v := by
  have h := isometry_geodesicFlow_point v
  have hc : Continuous fun t ↦ geodesicFlow t v :=
    geodesicFlow.continuous continuous_id continuous_const
  exact .of_continuous_injective_isClosedMap hc
    (fun s t hst ↦ h.injective (congrArg UnitTangent.point hst))
    (isProperMap_of_comp_of_t2 hc UnitTangent.continuous_point
      h.isClosedEmbedding.isProperMap).isClosedMap

end GeodesicFlowSL2
