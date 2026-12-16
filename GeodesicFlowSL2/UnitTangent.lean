/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.FixedPoints
public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import Mathlib.Analysis.Complex.UpperHalfPlane.ProperAction
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup

/-! # Unit tangent vectors of the hyperbolic plane

A tangent vector of the upper half-plane at `z` is a complex number `v`; its hyperbolic length is
`‖v‖ / im z`. The type `UnitTangent` consists of the pairs `(z, v)` with `‖v‖ = im z`.

* `SL(2, ℝ)` acts on `UnitTangent` by `g • (z, v) = (g • z, v / (c z + d) ^ 2)`.
  `hasDerivAt_smul` says that this is the action by derivatives.
* `frame g` is the image of the vertical unit vector at `i` under `g`. The map
  `frame : SL(2, ℝ) → UnitTangent` is continuous, proper, equivariant and surjective, and
  `frame g = frame h` exactly when `g = h` or `g = -h`.
* `pslHomeomorph : PSL(2, ℝ) ≃ₜ UnitTangent`.
* `quotientFrame Γ : Γ \ SL(2, ℝ) → Γ \ UnitTangent` is a quotient map for every subgroup `Γ`; it is
  injective exactly when `-1 ∈ Γ`, and then it is a homeomorphism.
-/
@[expose] public section
noncomputable section
namespace GeodesicFlowSL2
open Function Matrix Set Topology UpperHalfPlane
open scoped MatrixGroups

/-! ### Möbius transformations of determinant one -/

/-- The entries of a matrix in `SL(2, ℝ)` satisfy `a d - b c = 1`. -/
theorem det_eq_one (g : SL(2, ℝ)) : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 :=
  (Matrix.det_fin_two _).symm.trans g.det_coe

/-- A map to `SL(2, ℝ)` is continuous if its four entries are. -/
theorem continuous_SL2R {X : Type*} [TopologicalSpace X] {f : X → SL(2, ℝ)}
    (h₀₀ : Continuous fun x ↦ f x 0 0) (h₀₁ : Continuous fun x ↦ f x 0 1)
    (h₁₀ : Continuous fun x ↦ f x 1 0) (h₁₁ : Continuous fun x ↦ f x 1 1) : Continuous f := by
  refine continuous_induced_rng.mpr (continuous_matrix fun i j ↦ ?_)
  fin_cases i <;> fin_cases j <;> assumption

/-- The denominator `c z + d` of the Möbius transformation of `g`. -/
theorem denom_eq (g : SL(2, ℝ)) (z : ℂ) : denom g z = g 1 0 * z + g 1 1 := rfl

/-- The numerator `a z + b` of the Möbius transformation of `g`. -/
theorem num_eq (g : SL(2, ℝ)) (z : ℂ) : num g z = g 0 0 * z + g 0 1 := rfl

/-- The action of `SL(2, ℝ)` on the upper half-plane by `z ↦ (a z + b) / (c z + d)`. -/
theorem coe_smul_eq (g : SL(2, ℝ)) (z : ℍ) : (↑(g • z) : ℂ) = num g z / denom g z :=
  coe_specialLinearGroup_apply g z

/-- The matrix `g` acts on the upper half-plane as its image in `GL(2, ℝ)`. -/
theorem toGL_smul (g : SL(2, ℝ)) (z : ℍ) : (g : GL (Fin 2) ℝ) • z = g • z := rfl

/-- The inclusion of `SL(2, ℝ)` in `GL(2, ℝ)` commutes with the sign change. -/
theorem toGL_neg (g : SL(2, ℝ)) : ((-g : SL(2, ℝ)) : GL (Fin 2) ℝ) = -(g : GL (Fin 2) ℝ) := by
  ext i j
  simp

/-- A matrix and its negative act in the same way on the hyperbolic plane. -/
theorem neg_smul_point (g : SL(2, ℝ)) (z : ℍ) : -g • z = g • z := by
  rw [← toGL_smul, toGL_neg, UpperHalfPlane.neg_smul, toGL_smul]

/-- The automorphy factor is a cocycle. -/
theorem denom_mul (g h : SL(2, ℝ)) (z : ℍ) :
    denom ↑(g * h) z = denom g ↑(h • z) * denom h z := by
  rw [coe_smul_eq, ← denom_cocycle _ _ z.im_ne_zero]
  simp

/-- The imaginary part of `g • z` is `im z / |c z + d| ^ 2`. -/
theorem im_smul_eq (g : SL(2, ℝ)) (z : ℍ) : (g • z).im = z.im / ‖denom g z‖ ^ 2 := by
  rw [← toGL_smul, im_smul_eq_div_normSq, Complex.normSq_eq_norm_sq]
  simp

/-- **Chain rule for Möbius transformations.** If a curve `c` in the upper half-plane has velocity
`v` at time `t`, then `g • c` has velocity `v / (g₁₀ c(t) + g₁₁) ^ 2`. -/
theorem hasDerivAt_smul {c : ℝ → ℍ} {v : ℂ} {t : ℝ}
    (hc : HasDerivAt (fun s ↦ (c s : ℂ)) v t) (g : SL(2, ℝ)) :
    HasDerivAt (fun s ↦ (↑(g • c s) : ℂ)) (v / denom g (c t) ^ 2) t := by
  have hg : HasDerivAt (fun z : ℂ ↦ (↑(g • ofComplex z) : ℂ)) (1 / denom g (c t) ^ 2) (c t) := by
    simpa [toGL_smul] using (hasStrictDerivAt_smul (g := g) (by simp) (c t)).hasDerivAt
  simpa [Function.comp_def, div_eq_mul_inv] using hg.scomp t hc

/-! ### Unit tangent vectors -/

/-- The unit tangent vectors of the hyperbolic plane: pairs of a point `z` in the upper half-plane
and a complex number `v` with `‖v‖ = im z`. -/
@[ext]
structure UnitTangent where
  /-- The base point. -/
  point : ℍ
  /-- The tangent vector, in the coordinate of the upper half-plane. -/
  vector : ℂ
  /-- The hyperbolic length `‖v‖ / im z` is equal to one. -/
  norm_vector : ‖vector‖ = point.im

namespace UnitTangent

/-- Unit tangent vectors carry the topology of `ℍ × ℂ`. -/
instance : TopologicalSpace UnitTangent :=
  .induced (fun v ↦ (v.point, v.vector)) inferInstance

/-- By definition, the topology of `UnitTangent` is induced from `ℍ × ℂ`. -/
theorem isEmbedding_prodMk : IsEmbedding fun v : UnitTangent ↦ (v.point, v.vector) :=
  ⟨⟨rfl⟩, fun _ _ h ↦ UnitTangent.ext (congrArg Prod.fst h) (congrArg Prod.snd h)⟩

/-- The set of unit tangent vectors is closed in `ℍ × ℂ`. -/
theorem isClosedEmbedding_prodMk :
    IsClosedEmbedding fun v : UnitTangent ↦ (v.point, v.vector) := by
  refine ⟨isEmbedding_prodMk, ?_⟩
  have h : range (fun v : UnitTangent ↦ (v.point, v.vector)) = {p : ℍ × ℂ | ‖p.2‖ = p.1.im} := by
    ext p
    exact ⟨fun ⟨v, hv⟩ ↦ hv ▸ v.norm_vector, fun hp ↦ ⟨⟨p.1, p.2, hp⟩, rfl⟩⟩
  rw [h]
  exact isClosed_eq continuous_snd.norm (continuous_im.comp continuous_fst)

/-- The base point depends continuously on the unit tangent vector. -/
@[fun_prop]
theorem continuous_point : Continuous point := continuous_fst.comp isEmbedding_prodMk.continuous

/-- The vector depends continuously on the unit tangent vector. -/
@[fun_prop]
theorem continuous_vector : Continuous vector := continuous_snd.comp isEmbedding_prodMk.continuous

/-- The space of unit tangent vectors is Hausdorff. -/
instance : T2Space UnitTangent := isEmbedding_prodMk.t2Space

/-- The space of unit tangent vectors is locally compact. -/
instance : LocallyCompactSpace UnitTangent := isClosedEmbedding_prodMk.locallyCompactSpace

/-- A unit tangent vector is nonzero. -/
theorem vector_ne_zero (v : UnitTangent) : v.vector ≠ 0 :=
  norm_ne_zero_iff.mp (v.norm_vector.trans_ne v.point.im_ne_zero)

/-- The action of `SL(2, ℝ)` on unit tangent vectors by derivatives of Möbius transformations. -/
instance : MulAction SL(2, ℝ) UnitTangent where
  smul g v := ⟨g • v.point, v.vector / denom g v.point ^ 2, by
    rw [norm_div, norm_pow, v.norm_vector, im_smul_eq]⟩
  one_smul v := by
    ext
    · exact congrArg UpperHalfPlane.coe (one_smul _ v.point)
    · change v.vector / denom ↑(1 : SL(2, ℝ)) v.point ^ 2 = v.vector
      simp
  mul_smul g h v := by
    ext
    · exact congrArg UpperHalfPlane.coe (mul_smul g h v.point)
    · change v.vector / denom ↑(g * h) v.point ^ 2 =
        v.vector / denom h v.point ^ 2 / denom g ↑(h • v.point) ^ 2
      rw [denom_mul, mul_pow, div_div, mul_comm (denom _ _ ^ 2)]

/-- The base point of `g • v`. -/
@[simp]
theorem smul_point (g : SL(2, ℝ)) (v : UnitTangent) : (g • v).point = g • v.point := rfl

/-- The vector of `g • v` is the vector of `v` divided by `(c z + d) ^ 2`. -/
@[simp]
theorem smul_vector (g : SL(2, ℝ)) (v : UnitTangent) :
    (g • v).vector = v.vector / denom g v.point ^ 2 := rfl

/-- The action of `SL(2, ℝ)` on unit tangent vectors is jointly continuous. -/
instance : ContinuousSMul SL(2, ℝ) UnitTangent where
  continuous_smul := by
    rw [isEmbedding_prodMk.continuous_iff]
    have hp : Continuous fun p : SL(2, ℝ) × UnitTangent ↦ p.2.point := by fun_prop
    have hd : Continuous fun p : SL(2, ℝ) × UnitTangent ↦ denom p.1 p.2.point := by
      simp only [denom_eq]
      fun_prop
    exact (continuous_fst.smul hp).prodMk
      ((continuous_vector.comp continuous_snd).div₀ (hd.pow 2)
        fun p ↦ pow_ne_zero 2 (denom_ne_zero _ _))

/-- The vertical unit tangent vector at `i`. -/
def base : UnitTangent := ⟨I, Complex.I, by simp⟩

end UnitTangent

/-! ### Frames -/

/-- The unit tangent vector obtained by moving the vertical vector at `i` with `g`. -/
def frame (g : SL(2, ℝ)) : UnitTangent := g • UnitTangent.base

/-- The base point of `frame g` is `g • i`. -/
@[simp]
theorem frame_point (g : SL(2, ℝ)) : (frame g).point = g • I := rfl

/-- The vector of `frame g` is `i / (c i + d) ^ 2`, where `(c, d)` is the second row of `g`. -/
theorem frame_vector (g : SL(2, ℝ)) :
    (frame g).vector = Complex.I / (g 1 0 * Complex.I + g 1 1) ^ 2 := rfl

/-- The identity matrix corresponds to the vertical vector at `i`. -/
@[simp]
theorem frame_one : frame 1 = UnitTangent.base := one_smul _ _

/-- The frame map is equivariant for left multiplication. -/
theorem frame_mul (g h : SL(2, ℝ)) : frame (g * h) = g • frame h := mul_smul _ _ _

/-- The matrix `-1` acts trivially on unit tangent vectors. -/
@[simp]
theorem neg_smul_unitTangent (g : SL(2, ℝ)) (v : UnitTangent) : -g • v = g • v := by
  ext
  · exact congrArg UpperHalfPlane.coe (neg_smul_point g v.point)
  · rw [UnitTangent.smul_vector, UnitTangent.smul_vector, toGL_neg, denom_neg, neg_sq]

/-- A matrix and its negative have the same frame vector. -/
@[simp]
theorem frame_neg (g : SL(2, ℝ)) : frame (-g) = frame g := neg_smul_unitTangent _ _

/-- Every unit tangent vector is `frame g` for some `g`. -/
theorem frame_surjective : Surjective frame := by
  intro v
  -- Move the base point to `i`, then rotate with a square root of the direction.
  set h := toSL2R v.point
  set u := (h⁻¹ • v).vector
  have hp : (h⁻¹ • v).point = I := by
    rw [UnitTangent.smul_point, inv_smul_eq_iff]
    exact (toSL2R_smul_I _).symm
  have hu : ‖u‖ = 1 := by rw [(h⁻¹ • v).norm_vector, hp, I_im]
  have hu0 : u ≠ 0 := UnitTangent.vector_ne_zero _
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (Complex.I / u) two_pos
  have hwn : ‖w‖ = 1 := by
    have h' := congrArg norm hw
    rw [norm_pow, norm_div, Complex.norm_I, hu, div_one] at h'
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg w) two_ne_zero).mp h'
  have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (hwn.trans_ne one_ne_zero)
  let k : SL(2, ℝ) := ⟨!![w.re, -w.im; w.im, w.re], by
    rw [Matrix.det_fin_two_of, neg_mul, sub_neg_eq_add, ← Complex.normSq_apply,
      Complex.normSq_eq_norm_sq, hwn, one_pow]⟩
  have hd : (k 1 0 : ℂ) * Complex.I + k 1 1 = w := by
    rw [add_comm]
    exact Complex.re_add_im w
  have hn : (k 0 0 : ℂ) * Complex.I + k 0 1 = Complex.I * w := by
    change (w.re : ℂ) * Complex.I + (-w.im : ℝ) = _
    apply Complex.ext <;> simp
  have hk : frame k = h⁻¹ • v := by
    ext
    · rw [hp, frame_point, coe_smul_eq, num_eq, denom_eq, coe_I, hd, hn,
        mul_div_cancel_right₀ _ hw0]
    · rw [frame_vector, hd, hw, div_div_cancel₀ Complex.I_ne_zero]
  exact ⟨h * k, by rw [frame_mul, hk, smul_inv_smul]⟩

/-- `SL(2, ℝ)` acts transitively on the unit tangent vectors. -/
instance : MulAction.IsPretransitive SL(2, ℝ) UnitTangent := .of_orbit frame_surjective

/-- The stabilizer of the vertical vector at `i` consists of `1` and `-1`. -/
theorem smul_base_eq_iff {g : SL(2, ℝ)} : g • UnitTangent.base = UnitTangent.base ↔
    g = 1 ∨ g = -1 := by
  constructor
  · intro h
    have hp : (g : GL (Fin 2) ℝ) • I = I := congrArg UnitTangent.point h
    obtain ⟨h₁, h₂⟩ := (gl_smul_I_eq_I_iff_of_pos (by simp)).mp hp
    have hv : Complex.I / denom g I ^ 2 = Complex.I := congrArg UnitTangent.vector h
    rw [div_eq_iff (pow_ne_zero 2 (denom_ne_zero g I)), eq_comm, mul_eq_left₀ Complex.I_ne_zero,
      denom_eq, coe_I] at hv
    rcases sq_eq_one_iff.mp hv with h₃ | h₃
    · left
      have hc : g 1 0 = 0 := by simpa using congrArg Complex.im h₃
      have hd : g 1 1 = 1 := by simpa using congrArg Complex.re h₃
      ext i j
      fin_cases i <;> fin_cases j <;> simp_all
    · right
      have hc : g 1 0 = 0 := by simpa using congrArg Complex.im h₃
      have hd : g 1 1 = -1 := by simpa using congrArg Complex.re h₃
      ext i j
      fin_cases i <;> fin_cases j <;> simp_all
  · rintro (rfl | rfl) <;> simp

/-- Two matrices define the same unit tangent vector exactly when they agree up to sign. -/
theorem frame_eq_frame_iff {g h : SL(2, ℝ)} : frame g = frame h ↔ g = h ∨ g = -h := by
  have : frame g = frame h ↔ (h⁻¹ * g) • UnitTangent.base = UnitTangent.base := by
    rw [mul_smul, inv_smul_eq_iff]
    rfl
  rw [this, smul_base_eq_iff, inv_mul_eq_iff_eq_mul, inv_mul_eq_iff_eq_mul, mul_one, mul_neg,
    mul_one]

/-- The frame map is continuous. -/
@[fun_prop]
theorem continuous_frame : Continuous frame := continuous_id.smul continuous_const

/-- The frame map is proper. -/
theorem isProperMap_frame : IsProperMap frame :=
  isProperMap_of_comp_of_t2 continuous_frame UnitTangent.continuous_point isProperMap_smul_I

/-- The frame map is a quotient map. -/
theorem isQuotientMap_frame : IsQuotientMap frame :=
  isProperMap_frame.isClosedMap.isQuotientMap continuous_frame frame_surjective

/-- `SL(2, ℝ)` acts properly on the unit tangent vectors. -/
instance : ProperSMul SL(2, ℝ) UnitTangent :=
  MulAction.properSMul_of_proper_orbitMap isProperMap_frame

/-! ### `PSL(2, ℝ)` is the unit tangent bundle -/

/-- The center of `SL(2, ℝ)` consists of `1` and `-1`. -/
theorem mem_center_SL2R_iff {g : SL(2, ℝ)} : g ∈ Subgroup.center SL(2, ℝ) ↔ g = 1 ∨ g = -1 := by
  rw [SpecialLinearGroup.mem_center_iff]
  constructor
  · rintro ⟨r, hr, hg⟩
    rw [Fintype.card_fin] at hr
    rcases sq_eq_one_iff.mp hr with rfl | rfl
    · left
      ext i j
      simp [← hg]
    · right
      ext i j
      fin_cases i <;> fin_cases j <;> simp [← hg]
  · rintro (rfl | rfl)
    · exact ⟨1, by simp⟩
    · refine ⟨-1, by simp, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp

/-- Two matrices have the same class in `PSL(2, ℝ)` exactly when they agree up to sign. -/
theorem psl_mk_eq_mk_iff {g h : SL(2, ℝ)} : (g : PSL(2, ℝ)) = h ↔ g = h ∨ g = -h := by
  rw [eq_comm, QuotientGroup.eq, mem_center_SL2R_iff, inv_mul_eq_iff_eq_mul,
    inv_mul_eq_iff_eq_mul, mul_one, mul_neg, mul_one]

/-- The frame map on `PSL(2, ℝ)`. -/
def pslFrame : PSL(2, ℝ) → UnitTangent :=
  Quotient.lift frame fun _ _ h ↦ frame_eq_frame_iff.mpr (psl_mk_eq_mk_iff.mp (Quotient.sound h))

/-- The frame map on `PSL(2, ℝ)` in terms of representatives. -/
@[simp]
theorem pslFrame_mk (g : SL(2, ℝ)) : pslFrame (g : PSL(2, ℝ)) = frame g := rfl

/-- The frame map on `PSL(2, ℝ)` is a homeomorphism. -/
theorem isHomeomorph_pslFrame : IsHomeomorph pslFrame := by
  rw [isHomeomorph_iff_isQuotientMap_injective]
  constructor
  · exact .of_comp continuous_quotient_mk' (isQuotientMap_quotient_mk'.continuous_iff.mpr
      continuous_frame) isQuotientMap_frame
  · intro x y
    induction x using QuotientGroup.induction_on with
    | H g =>
      induction y using QuotientGroup.induction_on with
      | H h => exact fun hgh ↦ psl_mk_eq_mk_iff.mpr (frame_eq_frame_iff.mp hgh)

/-- `PSL(2, ℝ)` is homeomorphic to the space of unit tangent vectors of the hyperbolic plane, by the
orbit map of the vertical unit vector at `i`. -/
def pslHomeomorph : PSL(2, ℝ) ≃ₜ UnitTangent := isHomeomorph_pslFrame.homeomorph

/-- The homeomorphism `pslHomeomorph` in terms of representatives. -/
@[simp]
theorem pslHomeomorph_mk (g : SL(2, ℝ)) : pslHomeomorph (g : PSL(2, ℝ)) = frame g := rfl

/-! ### Quotients by a subgroup -/

section Quotient

variable (Γ : Subgroup SL(2, ℝ))

/-- The map `Γ \ SL(2, ℝ) → Γ \ UnitTangent` induced by the frame map. -/
def quotientFrame : MulAction.orbitRel.Quotient Γ SL(2, ℝ) →
    MulAction.orbitRel.Quotient Γ UnitTangent :=
  Quotient.map frame fun _ h ⟨γ, hγ⟩ ↦
    ⟨γ, (frame_mul (γ : SL(2, ℝ)) h).symm.trans (congrArg frame hγ)⟩

/-- The map `quotientFrame Γ` in terms of representatives. -/
@[simp]
theorem quotientFrame_mk (g : SL(2, ℝ)) :
    quotientFrame Γ (Quotient.mk _ g) = Quotient.mk _ (frame g) := rfl

/-- For every subgroup `Γ`, the map `Γ \ SL(2, ℝ) → Γ \ UnitTangent` is a quotient map. -/
theorem isQuotientMap_quotientFrame : IsQuotientMap (quotientFrame Γ) :=
  .of_comp continuous_quotient_mk'
    (isQuotientMap_quotient_mk'.continuous_iff.mpr (continuous_quotient_mk'.comp continuous_frame))
    (isQuotientMap_quotient_mk'.comp isQuotientMap_frame)

/-- Two matrices have the same image in `Γ \ UnitTangent` exactly when they agree in
`Γ \ SL(2, ℝ)` up to sign. -/
theorem quotientFrame_eq_iff {g h : SL(2, ℝ)} :
    quotientFrame Γ (Quotient.mk _ g) = quotientFrame Γ (Quotient.mk _ h) ↔
      ∃ γ ∈ Γ, g = γ * h ∨ g = -(γ * h) := by
  rw [quotientFrame_mk, quotientFrame_mk, Quotient.eq, MulAction.orbitRel_apply,
    MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨γ, hγ⟩
    refine ⟨γ, γ.2, ?_⟩
    rw [← frame_eq_frame_iff, frame_mul]
    exact hγ.symm
  · rintro ⟨γ, hγ, h'⟩
    rw [← frame_eq_frame_iff, frame_mul] at h'
    exact ⟨⟨γ, hγ⟩, h'.symm⟩

/-- The map `Γ \ SL(2, ℝ) → Γ \ UnitTangent` is injective exactly when `-1 ∈ Γ`. -/
theorem injective_quotientFrame_iff : Injective (quotientFrame Γ) ↔ -1 ∈ Γ := by
  constructor
  · intro h
    have h' : quotientFrame Γ (Quotient.mk _ (-1)) = quotientFrame Γ (Quotient.mk _ 1) := by simp
    obtain ⟨γ, hγ⟩ := Quotient.exact (h h')
    have : (γ : SL(2, ℝ)) = -1 := (mul_one _).symm.trans hγ
    exact this ▸ γ.2
  · intro hΓ x y
    induction x using Quotient.inductionOn with
    | h g =>
      induction y using Quotient.inductionOn with
      | h h =>
        intro hgh
        obtain ⟨γ, hγ, rfl | rfl⟩ := (quotientFrame_eq_iff Γ).mp hgh
        · exact Quotient.sound ⟨⟨γ, hγ⟩, rfl⟩
        · exact Quotient.sound ⟨⟨-1 * γ, Γ.mul_mem hΓ hγ⟩, by
            change -1 * γ * h = _
            rw [neg_mul, one_mul, neg_mul]⟩

/-- If `-1 ∈ Γ`, then `Γ \ SL(2, ℝ)` is homeomorphic to the quotient by `Γ` of the space of unit
tangent vectors. -/
def quotientHomeomorph (hΓ : -1 ∈ Γ) : MulAction.orbitRel.Quotient Γ SL(2, ℝ) ≃ₜ
    MulAction.orbitRel.Quotient Γ UnitTangent :=
  (isHomeomorph_iff_isQuotientMap_injective.mpr
    ⟨isQuotientMap_quotientFrame Γ, (injective_quotientFrame_iff Γ).mpr hΓ⟩).homeomorph

/-- The homeomorphism `quotientHomeomorph` in terms of representatives. -/
@[simp]
theorem quotientHomeomorph_mk (hΓ : -1 ∈ Γ) (g : SL(2, ℝ)) :
    quotientHomeomorph Γ hΓ (Quotient.mk _ g) = Quotient.mk _ (frame g) := rfl

end Quotient

end GeodesicFlowSL2
