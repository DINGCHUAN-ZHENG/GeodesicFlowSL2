/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import GeodesicFlowSL2.QuotientFlow
public import Mathlib.NumberTheory.ModularForms.ArithmeticSubgroups

/-! # Example: the modular group

The image of `SL(2, ℤ)` in `SL(2, ℝ)` is discrete and contains `-1`. The shortest closed orbit of
the geodesic flow on the quotient of the unit tangent vectors by this group has length
`2 * arcosh (3 / 2) = 2 * log ((3 + √5) / 2)`. It comes from the hyperbolic matrix `!![2, 1; 1, 1]`.

The group contains elliptic elements, and the circles of this library are embedded in
`Γ \ UnitTangent`, not in `Γ \ ℍ`. The example shows the difference: the axis of `!![2, 1; 1, 1]`
passes through the fixed point `i` of the half turn `!![0, -1; 1, 0]`, and the image of the closed
orbit in `Γ \ ℍ` turns back there (`exists_shortest_orbit_folded`).
-/
@[expose] public section
noncomputable section
namespace GeodesicFlowSL2
open Function Matrix Set Topology UpperHalfPlane
open scoped MatrixGroups

/-- The image of `SL(2, ℤ)` in `SL(2, ℝ)`. -/
def modularGroup : Subgroup SL(2, ℝ) := (SpecialLinearGroup.map (Int.castRingHom ℝ)).range

/-- The modular group is a discrete subgroup of `SL(2, ℝ)`. -/
instance : DiscreteTopology modularGroup :=
  SpecialLinearGroup.discreteSpecialLinearGroupIntRangeSL

/-- The modular group contains `-1`. -/
theorem neg_one_mem_modularGroup : -1 ∈ modularGroup :=
  ⟨-1, by ext i j; fin_cases i <;> fin_cases j <;> simp⟩

/-- The trace of an element of the modular group is an integer. -/
theorem exists_trace_eq_intCast {g : SL(2, ℝ)} (hg : g ∈ modularGroup) :
    ∃ n : ℤ, (g : Matrix (Fin 2) (Fin 2) ℝ).trace = n := by
  obtain ⟨m, rfl⟩ := hg
  exact ⟨m 0 0 + m 1 1, by simp [Matrix.trace_fin_two]⟩

/-- The matrix `!![2, 1; 1, 1]` in `SL(2, ℤ)`. -/
def catMatrix : SL(2, ℤ) := ⟨!![2, 1; 1, 1], by norm_num [Matrix.det_fin_two_of]⟩

/-- The trace of `!![2, 1; 1, 1]` is three. -/
theorem trace_catMatrix : ((SpecialLinearGroup.map (Int.castRingHom ℝ) catMatrix : SL(2, ℝ)) :
    Matrix (Fin 2) (Fin 2) ℝ).trace = 3 := by
  rw [Matrix.trace_fin_two]
  change ((2 : ℤ) : ℝ) + ((1 : ℤ) : ℝ) = 3
  norm_num

/-- The image of `!![2, 1; 1, 1]` in `SL(2, ℝ)` is hyperbolic. -/
theorem isHyperbolic_catMatrix : ((SpecialLinearGroup.map (Int.castRingHom ℝ) catMatrix :
    SL(2, ℝ)) : GL (Fin 2) ℝ).IsHyperbolic := by
  rw [isHyperbolic_iff, trace_catMatrix]
  norm_num

/-- The translation length of `!![2, 1; 1, 1]`. -/
theorem translationLength_catMatrix :
    translationLength (SpecialLinearGroup.map (Int.castRingHom ℝ) catMatrix) =
      2 * Real.arcosh (3 / 2) := by
  rw [translationLength_eq_arcosh isHyperbolic_catMatrix, trace_catMatrix]
  norm_num

/-- The number `arcosh (3 / 2)` as a logarithm. -/
theorem arcosh_three_halves : Real.arcosh (3 / 2) = Real.log ((3 + √5) / 2) := by
  have h : √((3 / 2 : ℝ) ^ 2 - 1) = √5 / 2 := by
    rw [show (3 / 2 : ℝ) ^ 2 - 1 = 5 / 2 ^ 2 by norm_num, Real.sqrt_div' _ (by positivity),
      Real.sqrt_sq (by positivity)]
  rw [Real.arcosh, h, add_div]

/-- **The shortest closed geodesic of the modular orbifold.** The least positive period of the
geodesic flow on the quotient of the unit tangent vectors by the image of `SL(2, ℤ)` is
`2 * arcosh (3 / 2)`. This is `2 * log ((3 + √5) / 2)` by `arcosh_three_halves`. -/
theorem isLeast_periods_modularGroup :
    IsLeast {t : ℝ | 0 < t ∧ ∃ x, t ∈ periods (quotientGeodesicFlow modularGroup) x}
      (2 * Real.arcosh (3 / 2)) := by
  have hpos : 0 < 2 * Real.arcosh (3 / 2) :=
    mul_pos two_pos (Real.arcosh_pos (by norm_num))
  constructor
  · obtain ⟨h, hh, -⟩ := exists_axis_eq_range_geodesic isHyperbolic_catMatrix
    refine ⟨hpos, Quotient.mk _ (frame h), (mem_periods_iff _ hpos).mpr
      ⟨_, ⟨catMatrix, rfl⟩, isHyperbolic_catMatrix, translationLength_catMatrix, fun s ↦ ?_⟩⟩
    rw [hh, geodesicFlow_frame_point]
    exact mem_range_self s
  · rintro t ⟨ht, x, hx⟩
    induction x using Quotient.inductionOn with
    | h v =>
      obtain ⟨γ, hγ, hh, rfl, -⟩ := (mem_periods_iff _ ht).mp hx
      rw [translationLength_eq_arcosh hh]
      gcongr
      rw [Real.arcosh_le_arcosh (by norm_num) (by positivity [isHyperbolic_iff.mp hh])]
      gcongr
      rw [isHyperbolic_iff] at hh
      obtain ⟨n, hn⟩ := exists_trace_eq_intCast hγ
      rw [hn] at hh ⊢
      norm_cast at hh ⊢

/-! ### The image of the shortest closed orbit in the quotient of the hyperbolic plane -/

/-- In the quotient of the hyperbolic plane by the modular group every geodesic with initial point
`i` turns back at `i`: its points at the times `s` and `-s` have the same class. -/
theorem mk_geodesic_neg_modularGroup {g : SL(2, ℝ)} (hg : g • I = I) (s : ℝ) :
    (Quotient.mk _ (geodesic g (-s)) : MulAction.orbitRel.Quotient modularGroup ℍ) =
      Quotient.mk _ (geodesic g s) := by
  obtain ⟨h₁, h₂⟩ := (gl_smul_I_eq_I_iff_of_pos (g := g) (by simp)).mp hg
  change g 0 0 = g 1 1 at h₁
  change g 0 1 = -g 1 0 at h₂
  -- The half turn about `i` belongs to the modular group and commutes with `g`.
  have hS : rotationMatrix (Real.pi / 2) ∈ modularGroup :=
    ⟨ModularGroup.S, by ext i j; fin_cases i <;> fin_cases j <;> simp [ModularGroup.S]⟩
  have hc : rotationMatrix (Real.pi / 2) * g = g * rotationMatrix (Real.pi / 2) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, h₁, h₂]
  refine Quotient.sound ⟨⟨_, hS⟩, ?_⟩
  change rotationMatrix (Real.pi / 2) • geodesic g s = geodesic g (-s)
  rw [← geodesic_mul, hc, geodesic, mul_assoc, rotationMatrix_pi_div_two_mul_diagExp, ← mul_assoc,
    mul_smul, rotationMatrix_smul_I, geodesic]

/-- **The shortest closed orbit is folded in `Γ \ ℍ`.** For the modular group there is a unit
tangent vector `v` at the point `i` whose class returns to itself after the least possible time
`2 * arcosh (3 / 2)`, such that the base points at the times `s` and `-s` have the same class in the
quotient of the hyperbolic plane. So the orbit of `v` is an embedded circle in the quotient of the
unit tangent vectors, and the projection of this circle to the quotient of the hyperbolic plane is
not injective. -/
theorem exists_shortest_orbit_folded : ∃ v : UnitTangent, v.point = I ∧
    2 * Real.arcosh (3 / 2) ∈ periods (quotientGeodesicFlow modularGroup) (Quotient.mk _ v) ∧
    ∀ s, (Quotient.mk _ (geodesicFlow (-s) v).point : MulAction.orbitRel.Quotient modularGroup ℍ) =
      Quotient.mk _ (geodesicFlow s v).point := by
  obtain ⟨h, hh, -⟩ := exists_axis_eq_range_geodesic isHyperbolic_catMatrix
  obtain ⟨r, hr⟩ : I ∈ range (geodesic h) := hh ▸ (I_mem_axis_iff isHyperbolic_catMatrix).mpr rfl
  have hg : (h * diagExp r) • I = I := hr
  refine ⟨frame (h * diagExp r), hg, (mem_periods_iff _ ?_).mpr
    ⟨_, ⟨catMatrix, rfl⟩, isHyperbolic_catMatrix, translationLength_catMatrix, fun s ↦ ?_⟩,
    fun s ↦ ?_⟩
  · exact translationLength_catMatrix ▸ translationLength_pos isHyperbolic_catMatrix
  · rw [hh, geodesicFlow_frame_point, geodesic_mul_diagExp]
    exact mem_range_self _
  · rw [geodesicFlow_frame_point, geodesicFlow_frame_point]
    exact mk_geodesic_neg_modularGroup hg s

end GeodesicFlowSL2
