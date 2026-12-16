/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import GeodesicFlowSL2.Hyperbolic

/-! # Common endpoints of axes in a discrete group

A hyperbolic matrix `g` has exactly two fixed points in `OnePoint ℝ = ℝ ∪ {∞}`, the endpoints at
infinity of its axis.

* `axis_eq_of_smul_eq`: if two hyperbolic elements of a discrete subgroup of `SL(2, ℝ)` have a
  common fixed point at infinity, then they have the same axis.
* `exists_isHyperbolic_axis_ne`: the conclusion fails without discreteness. The example consists of
  `diagExp 1` and `diagExp 1 * unipotent 1`, see `axis_diagExp_mul_unipotent_ne`.

The main step is `eq_zero_of_conj_mem`: if a discrete group contains `f * diagExp s * f⁻¹` with
`s ≠ 0` and `f * (diagExp t * unipotent u) * f⁻¹`, then `u = 0`. Otherwise conjugating the second
element by powers of the first gives infinitely many elements of the group which accumulate at
`f * diagExp t * f⁻¹`.
-/
@[expose] public section
noncomputable section
namespace GeodesicFlowSL2
open Filter Function Matrix Set Topology UpperHalfPlane
open scoped MatrixGroups

/-! ### The two fixed points at infinity -/

/-- A matrix and its negative act in the same way on the points at infinity. -/
theorem neg_smul_onePoint (g : SL(2, ℝ)) (c : OnePoint ℝ) :
    ((-g : SL(2, ℝ)) : GL (Fin 2) ℝ) • c = (g : GL (Fin 2) ℝ) • c := by
  rw [toGL_neg, OnePoint.neg_smul]

/-- If `g = h * diagExp t * h⁻¹` up to sign and `t ≠ 0`, then the fixed points of `g` at infinity
are `h • ∞` and `h • 0`. -/
theorem smul_eq_self_iff_of_eq_conj {g h : SL(2, ℝ)} {t : ℝ} (ht : t ≠ 0)
    (hg : g = h * diagExp t * h⁻¹ ∨ g = -(h * diagExp t * h⁻¹)) {c : OnePoint ℝ} :
    (g : GL (Fin 2) ℝ) • c = c ↔ c = (h : GL (Fin 2) ℝ) • (OnePoint.infty : OnePoint ℝ) ∨
      c = (h : GL (Fin 2) ℝ) • ((0 : ℝ) : OnePoint ℝ) := by
  have hg' : (g : GL (Fin 2) ℝ) • c = ((h * diagExp t * h⁻¹ : SL(2, ℝ)) : GL (Fin 2) ℝ) • c := by
    rcases hg with rfl | rfl
    · rfl
    · exact neg_smul_onePoint _ c
  obtain ⟨d, rfl⟩ : ∃ d, (h : GL (Fin 2) ℝ) • d = c := ⟨(h : GL (Fin 2) ℝ)⁻¹ • c, smul_inv_smul _ _⟩
  rw [hg', map_mul, map_mul, map_inv, mul_smul, mul_smul, inv_smul_smul, smul_left_cancel_iff,
    smul_left_cancel_iff, smul_left_cancel_iff]
  cases d with
  | infty => simp [OnePoint.smul_infty_eq_self_iff]
  | coe x =>
    have hx : ((diagExp t : SL(2, ℝ)) : GL (Fin 2) ℝ) • (x : OnePoint ℝ) =
        ((Real.exp t * x : ℝ) : OnePoint ℝ) := by
      have h₁ : Real.exp t = Real.exp (t / 2) * Real.exp (t / 2) := by
        rw [← Real.exp_add, add_halves]
      rw [OnePoint.smul_some_eq_ite, h₁]
      simp [Real.exp_neg, mul_right_comm]
    rw [hx, OnePoint.coe_eq_coe, OnePoint.coe_eq_coe, mul_left_eq_self₀,
      Real.exp_eq_one_iff]
    simp [ht]

/-- A hyperbolic matrix has exactly two fixed points at infinity. -/
theorem exists_forall_smul_eq_self_iff {g : SL(2, ℝ)} (hg : (g : GL (Fin 2) ℝ).IsHyperbolic) :
    ∃ c₁ c₂ : OnePoint ℝ, c₁ ≠ c₂ ∧ ∀ c, (g : GL (Fin 2) ℝ) • c = c ↔ c = c₁ ∨ c = c₂ := by
  obtain ⟨hl, h, hgt⟩ := exists_eq_conj_diagExp hg
  refine ⟨_, _, ?_, fun c ↦ smul_eq_self_iff_of_eq_conj hl.ne' hgt⟩
  rw [Ne, smul_left_cancel_iff]
  exact OnePoint.infty_ne_coe 0

/-! ### Discreteness -/

variable {Γ : Subgroup SL(2, ℝ)}

/-- A sequence in a discrete subgroup of `SL(2, ℝ)` which converges in `SL(2, ℝ)` is eventually
equal to its limit. -/
theorem eventually_eq_of_tendsto [DiscreteTopology Γ] {x : ℕ → SL(2, ℝ)} {y : SL(2, ℝ)}
    (hx : ∀ n, x n ∈ Γ) (hy : Tendsto x atTop (𝓝 y)) : ∀ᶠ n in atTop, x n = y := by
  have hΓ : IsClosed (Γ : Set SL(2, ℝ)) := Subgroup.isClosed_of_discreteTopology
  have hyΓ : y ∈ Γ := hΓ.mem_of_tendsto hy (.of_forall hx)
  have h : Tendsto (fun n ↦ (⟨x n, hx n⟩ : Γ)) atTop (𝓝 ⟨y, hyΓ⟩) := tendsto_subtype_rng.mpr hy
  rw [nhds_discrete, tendsto_pure] at h
  exact h.mono fun n hn ↦ congrArg Subtype.val hn

/-- If a discrete group contains `f * diagExp s * f⁻¹` with `s ≠ 0` and
`f * (diagExp t * unipotent u) * f⁻¹`, then `u = 0`. -/
theorem eq_zero_of_conj_mem [DiscreteTopology Γ] {f : SL(2, ℝ)} {s t u : ℝ} (hs : s ≠ 0)
    (h₁ : f * diagExp s * f⁻¹ ∈ Γ) (h₂ : f * (diagExp t * unipotent u) * f⁻¹ ∈ Γ) : u = 0 := by
  wlog hs' : s < 0 generalizing s
  · refine this (neg_ne_zero.mpr hs) ?_ (neg_lt_zero.mpr (hs.lt_or_gt.resolve_left hs'))
    simpa [diagExp_neg, mul_assoc] using Γ.inv_mem h₁
  -- Conjugation by the `n`-th power of the first element replaces `u` by `exp (n * s) * u`.
  have h₃ (n : ℕ) : f * (diagExp t * unipotent (Real.exp s ^ n * u)) * f⁻¹ ∈ Γ := by
    have h := Γ.mul_mem (Γ.mul_mem (Γ.zpow_mem h₁ n) h₂) (Γ.inv_mem (Γ.zpow_mem h₁ n))
    convert h using 1
    rw [← Real.exp_nat_mul, conj_zpow, diagExp_zpow, Int.cast_natCast]
    have : diagExp t * unipotent (Real.exp (n * s) * u) * diagExp (n * s) =
        diagExp (n * s) * (diagExp t * unipotent u) := by
      rw [mul_assoc, ← diagExp_mul_unipotent, ← mul_assoc, ← mul_assoc, diagExp_comm]
    rw [← mul_inv_eq_iff_eq_mul.mpr this.symm]
    group
  have h₄ : Tendsto (fun n : ℕ ↦ f * (diagExp t * unipotent (Real.exp s ^ n * u)) * f⁻¹) atTop
      (𝓝 (f * (diagExp t * unipotent 0) * f⁻¹)) := by
    have h : Tendsto (fun n : ℕ ↦ Real.exp s ^ n * u) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos s).le
        (Real.exp_lt_one_iff.mpr hs')).mul_const u
    have hc : Continuous fun v : ℝ ↦ f * (diagExp t * unipotent v) * f⁻¹ := by fun_prop
    exact (hc.tendsto 0).comp h
  obtain ⟨n, hn⟩ := (eventually_eq_of_tendsto h₃ h₄).exists
  have h₅ : unipotent (Real.exp s ^ n * u) = unipotent 0 :=
    mul_left_cancel (mul_left_cancel (mul_right_cancel hn))
  have h₆ : Real.exp s ^ n * u = 0 :=
    congrArg (fun m : SL(2, ℝ) ↦ m 0 1) h₅
  exact (mul_eq_zero.mp h₆).resolve_left (pow_ne_zero n (Real.exp_pos s).ne')

/-- If two hyperbolic elements of a discrete group have a common fixed point at infinity, then one
matrix diagonalizes both of them, up to sign. -/
theorem exists_common_conj [DiscreteTopology Γ] {g₁ g₂ : SL(2, ℝ)} (h₁ : g₁ ∈ Γ) (h₂ : g₂ ∈ Γ)
    (hg₁ : (g₁ : GL (Fin 2) ℝ).IsHyperbolic) (hg₂ : (g₂ : GL (Fin 2) ℝ).IsHyperbolic)
    {c : OnePoint ℝ} (hc₁ : (g₁ : GL (Fin 2) ℝ) • c = c) (hc₂ : (g₂ : GL (Fin 2) ℝ) • c = c) :
    ∃ (f : SL(2, ℝ)) (s t : ℝ), s ≠ 0 ∧ t ≠ 0 ∧
      (g₁ = f * diagExp s * f⁻¹ ∨ g₁ = -(f * diagExp s * f⁻¹)) ∧
      (g₂ = f * diagExp t * f⁻¹ ∨ g₂ = -(f * diagExp t * f⁻¹)) := by
  obtain ⟨f, s, hf, hs, h₃⟩ := exists_eq_conj_diagExp_of_smul_eq hg₁ hc₁
  obtain ⟨t, u, h₄⟩ := exists_eq_conj_of_smul_eq hf hc₂
  have ht : t ≠ 0 := by
    rintro rfl
    rw [isHyperbolic_iff, abs_trace_of_eq_conj h₄] at hg₂
    simp at hg₂
  -- Passing to squares removes the signs.
  have h₅ : f * diagExp (s + s) * f⁻¹ ∈ Γ := by
    convert Γ.mul_mem h₁ h₁ using 1
    rw [diagExp_add]
    rcases h₃ with h | h <;> rw [h] <;> simp [mul_assoc]
  have h₆ : f * (diagExp (t + t) * unipotent ((Real.exp (-t) + 1) * u)) * f⁻¹ ∈ Γ := by
    convert Γ.mul_mem h₂ h₂ using 1
    rw [← diagExp_mul_unipotent_mul_self]
    rcases h₄ with h | h <;> rw [h] <;> simp [mul_assoc]
  obtain rfl : u = 0 :=
    (mul_eq_zero.mp (eq_zero_of_conj_mem (add_self_eq_zero.not.mpr hs) h₅ h₆)).resolve_left
      (by positivity)
  exact ⟨f, s, t, hs, ht, h₃, by simpa using h₄⟩

/-- **Common endpoint lemma.** If two hyperbolic elements of a discrete subgroup of `SL(2, ℝ)` have
a common fixed point at infinity, then they have the same axis. -/
theorem axis_eq_of_smul_eq [DiscreteTopology Γ] {g₁ g₂ : SL(2, ℝ)} (h₁ : g₁ ∈ Γ) (h₂ : g₂ ∈ Γ)
    (hg₁ : (g₁ : GL (Fin 2) ℝ).IsHyperbolic) (hg₂ : (g₂ : GL (Fin 2) ℝ).IsHyperbolic)
    {c : OnePoint ℝ} (hc₁ : (g₁ : GL (Fin 2) ℝ) • c = c) (hc₂ : (g₂ : GL (Fin 2) ℝ) • c = c) :
    axis g₁ = axis g₂ := by
  obtain ⟨f, s, t, hs, ht, h₃, h₄⟩ := exists_common_conj h₁ h₂ hg₁ hg₂ hc₁ hc₂
  rw [axis_of_eq_conj hs h₃, axis_of_eq_conj ht h₄]

/-- If two hyperbolic elements of a discrete subgroup of `SL(2, ℝ)` have one common fixed point at
infinity, then all their fixed points at infinity are the same. -/
theorem smul_eq_self_iff_of_smul_eq [DiscreteTopology Γ] {g₁ g₂ : SL(2, ℝ)} (h₁ : g₁ ∈ Γ)
    (h₂ : g₂ ∈ Γ) (hg₁ : (g₁ : GL (Fin 2) ℝ).IsHyperbolic)
    (hg₂ : (g₂ : GL (Fin 2) ℝ).IsHyperbolic) {c : OnePoint ℝ} (hc₁ : (g₁ : GL (Fin 2) ℝ) • c = c)
    (hc₂ : (g₂ : GL (Fin 2) ℝ) • c = c) (d : OnePoint ℝ) :
    (g₁ : GL (Fin 2) ℝ) • d = d ↔ (g₂ : GL (Fin 2) ℝ) • d = d := by
  obtain ⟨f, s, t, hs, ht, h₃, h₄⟩ := exists_common_conj h₁ h₂ hg₁ hg₂ hc₁ hc₂
  rw [smul_eq_self_iff_of_eq_conj hs h₃, smul_eq_self_iff_of_eq_conj ht h₄]

/-- The matrices `diagExp t` and `diagExp t * unipotent u`, which both fix `∞`, have different axes
if `t` and `u` are different from zero. -/
theorem axis_diagExp_mul_unipotent_ne {t u : ℝ} (ht : t ≠ 0) (hu : u ≠ 0) :
    axis (diagExp t * unipotent u) ≠ axis (diagExp t) := by
  intro h
  obtain ⟨v, hv⟩ := diagExp_mul_unipotent_eq_conj ht u
  -- The point `i` lies on the second axis; if it lies on the first one, then `v = 0`.
  have hI : I ∈ axis (diagExp t) := by
    rw [mem_axis, translationLength_diagExp, dist_diagExp_smul_eq_iff ht, I_re]
  rw [← h, axis_of_eq_conj ht (.inl hv)] at hI
  obtain ⟨s, hs⟩ := hI
  have hv₀ : v = 0 := by
    have h₁ := congrArg UpperHalfPlane.re hs
    rwa [geodesic_eq_smul, ← coe_re, coe_unipotent_smul, Complex.add_re, coe_re, re_diagExp_smul,
      I_re, mul_zero, zero_add, Complex.ofReal_re] at h₁
  rw [hv₀, unipotent_zero, one_mul, inv_one, mul_one, mul_eq_left] at hv
  exact hu (congrArg (fun m : SL(2, ℝ) ↦ m 0 1) hv)

/-- Without discreteness the common endpoint lemma fails: there are two hyperbolic matrices with the
common fixed point `∞` and different axes, for example `diagExp 1` and
`diagExp 1 * unipotent 1`. -/
theorem exists_isHyperbolic_axis_ne : ∃ g₁ g₂ : SL(2, ℝ), (g₁ : GL (Fin 2) ℝ).IsHyperbolic ∧
    (g₂ : GL (Fin 2) ℝ).IsHyperbolic ∧
    (g₁ : GL (Fin 2) ℝ) • (OnePoint.infty : OnePoint ℝ) = OnePoint.infty ∧
    (g₂ : GL (Fin 2) ℝ) • (OnePoint.infty : OnePoint ℝ) = OnePoint.infty ∧ axis g₁ ≠ axis g₂ := by
  obtain ⟨v, hv⟩ := diagExp_mul_unipotent_eq_conj one_ne_zero 1
  exact ⟨diagExp 1, diagExp 1 * unipotent 1,
    isHyperbolic_of_eq_conj (h := 1) one_ne_zero (by simp),
    isHyperbolic_of_eq_conj one_ne_zero (.inl hv), OnePoint.smul_infty_eq_self_iff.mpr rfl,
    OnePoint.smul_infty_eq_self_iff.mpr (by simp [Matrix.mul_apply]),
    (axis_diagExp_mul_unipotent_ne one_ne_zero one_ne_zero).symm⟩

end GeodesicFlowSL2
