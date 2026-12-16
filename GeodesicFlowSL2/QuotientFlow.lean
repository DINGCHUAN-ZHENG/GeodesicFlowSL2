/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import GeodesicFlowSL2.CommonEndpoint
public import GeodesicFlowSL2.FlowPeriods

/-! # The geodesic flow on quotients by a subgroup

Let `Γ` be a subgroup of `SL(2, ℝ)`.

* `frameFlow Γ` is the flow on `Γ \ SL(2, ℝ)` induced by right multiplication by `diagExp t`.
* `quotientGeodesicFlow Γ` is the flow on `Γ \ UnitTangent` induced by the geodesic flow. The map
  `quotientFrame Γ` is a semiconjugacy from the first flow to the second one.
* `mem_periods_iff`: the positive periods of the class of a unit tangent vector `v` are the
  translation lengths of the hyperbolic elements of `Γ` whose axis contains the geodesic of `v`.
* `exists_smul_eq_shift_iff`: the same statement for a geodesic `c : ℝ → ℍ`, without tangent vectors
  and flows. An element of `Γ` shifts `c` by the time `t > 0` exactly when the image of `c` is the
  axis of a hyperbolic element of `Γ` with translation length `t`.
* If `Γ` is discrete, both quotients are Hausdorff and neither flow has a fixed point. So the
  periods of a point form a group `ℤ p` with `p ≥ 0`, and every orbit is either injectively
  parametrized by time or an embedded circle.
-/
@[expose] public section
noncomputable section
namespace GeodesicFlowSL2
open Filter Function Matrix Set Topology UpperHalfPlane
open scoped MatrixGroups

variable (Γ : Subgroup SL(2, ℝ))

/-! ### The two flows -/

/-- The flow `Γ g ↦ Γ g (diagExp t)` on `Γ \ SL(2, ℝ)`. -/
def frameFlow : Flow ℝ (MulAction.orbitRel.Quotient Γ SL(2, ℝ)) :=
  orbitQuotientFlow rightDiagonalFlow fun t γ g ↦ mul_assoc (γ : SL(2, ℝ)) g (diagExp t)

/-- The flow on `Γ \ SL(2, ℝ)` in terms of representatives. -/
@[simp]
theorem frameFlow_mk (t : ℝ) (g : SL(2, ℝ)) :
    frameFlow Γ t (Quotient.mk _ g) = Quotient.mk _ (g * diagExp t) := rfl

/-- The geodesic flow on the quotient by `Γ` of the space of unit tangent vectors. -/
def quotientGeodesicFlow : Flow ℝ (MulAction.orbitRel.Quotient Γ UnitTangent) :=
  orbitQuotientFlow geodesicFlow fun t γ v ↦ geodesicFlow_smul t (γ : SL(2, ℝ)) v

/-- The geodesic flow on `Γ \ UnitTangent` in terms of representatives. -/
@[simp]
theorem quotientGeodesicFlow_mk (t : ℝ) (v : UnitTangent) :
    quotientGeodesicFlow Γ t (Quotient.mk _ v) = Quotient.mk _ (geodesicFlow t v) := rfl

/-- The frame map intertwines right multiplication by `diagExp t` on `Γ \ SL(2, ℝ)` with the
geodesic flow on `Γ \ UnitTangent`. For `-1 ∈ Γ` it is a homeomorphism, see `quotientHomeomorph`. -/
theorem isSemiconjugacy_quotientFrame :
    Flow.IsSemiconjugacy (quotientFrame Γ) (frameFlow Γ) (quotientGeodesicFlow Γ) where
  cont := (isQuotientMap_quotientFrame Γ).continuous
  surj := (isQuotientMap_quotientFrame Γ).surjective
  semiconj t x := by
    induction x using Quotient.inductionOn with
    | h g => rw [frameFlow_mk, quotientFrame_mk, quotientFrame_mk, quotientGeodesicFlow_mk,
        geodesicFlow_frame]

/-! ### Periods -/

/-- Two matrices have the same class in `Γ \ SL(2, ℝ)` exactly when `g * h⁻¹ ∈ Γ`. -/
theorem mk_eq_mk_iff {g h : SL(2, ℝ)} :
    (Quotient.mk _ g : MulAction.orbitRel.Quotient Γ SL(2, ℝ)) = Quotient.mk _ h ↔
      g * h⁻¹ ∈ Γ := by
  rw [Quotient.eq, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨γ, rfl⟩
    change (γ : SL(2, ℝ)) * h * h⁻¹ ∈ Γ
    rw [mul_inv_cancel_right]
    exact γ.2
  · intro hgh
    exact ⟨⟨_, hgh⟩, inv_mul_cancel_right g h⟩

/-- The class of `g` in `Γ \ SL(2, ℝ)` has period `t` exactly when `g * diagExp t * g⁻¹ ∈ Γ`. -/
theorem mem_periods_frameFlow_iff {g : SL(2, ℝ)} {t : ℝ} :
    t ∈ periods (frameFlow Γ) (Quotient.mk _ g) ↔ g * diagExp t * g⁻¹ ∈ Γ := by
  rw [mem_periods, frameFlow_mk, mk_eq_mk_iff]

/-- The class of `frame g` in `Γ \ UnitTangent` has period `t` exactly when `g * diagExp t * g⁻¹` or
its negative belongs to `Γ`. -/
theorem mem_periods_quotientGeodesicFlow_iff {g : SL(2, ℝ)} {t : ℝ} :
    t ∈ periods (quotientGeodesicFlow Γ) (Quotient.mk _ (frame g)) ↔
      g * diagExp t * g⁻¹ ∈ Γ ∨ -(g * diagExp t * g⁻¹) ∈ Γ := by
  rw [mem_periods, quotientGeodesicFlow_mk, geodesicFlow_frame, ← quotientFrame_mk,
    ← quotientFrame_mk, quotientFrame_eq_iff]
  constructor
  · rintro ⟨γ, hγ, h | h⟩
    · left
      rwa [h, mul_inv_cancel_right]
    · right
      rwa [h, neg_mul, neg_neg, mul_inv_cancel_right]
  · rintro (h | h)
    · exact ⟨_, h, .inl (inv_mul_cancel_right _ _).symm⟩
    · refine ⟨_, h, .inr ?_⟩
      rw [neg_mul, neg_neg, inv_mul_cancel_right]

/-- An element `γ` shifts the geodesic of `v` by the time `t` exactly when it maps `v` to
`geodesicFlow t v`. -/
theorem smul_eq_geodesicFlow_iff {γ : SL(2, ℝ)} {v : UnitTangent} {t : ℝ} :
    γ • v = geodesicFlow t v ↔
      ∀ s, γ • (geodesicFlow s v).point = (geodesicFlow (s + t) v).point := by
  obtain ⟨g, rfl⟩ := frame_surjective v
  rw [← frame_mul, geodesicFlow_frame, frame_eq_frame_iff, ← geodesic_eq_geodesic_iff, funext_iff]
  refine forall_congr' fun s ↦ ?_
  rw [geodesic_mul, geodesic_mul_diagExp, geodesicFlow_frame_point, geodesicFlow_frame_point,
    add_comm]

/-- The class of `v` in `Γ \ UnitTangent` has period `t` exactly when some element of `Γ` maps `v`
to `geodesicFlow t v`. By `smul_eq_geodesicFlow_iff` such an element shifts the geodesic of `v` by
the time `t`. -/
theorem mem_periods_iff_exists_smul_eq {v : UnitTangent} {t : ℝ} :
    t ∈ periods (quotientGeodesicFlow Γ) (Quotient.mk _ v) ↔ ∃ γ ∈ Γ, γ • v = geodesicFlow t v := by
  rw [mem_periods, quotientGeodesicFlow_mk, Quotient.eq, MulAction.orbitRel_apply,
    MulAction.mem_orbit_iff]
  exact ⟨fun ⟨γ, h⟩ ↦ ⟨γ, γ.2, h⟩, fun ⟨γ, hγ, h⟩ ↦ ⟨⟨γ, hγ⟩, h⟩⟩

/-! ### Closed orbits and hyperbolic elements -/

/-- If `k` maps the imaginary axis into itself, then conjugation with `k` maps `diagExp t` to
itself or to its inverse. -/
theorem inv_mul_diagExp_mul_eq {k : SL(2, ℝ)} (hk : ∀ s, (geodesic k s).re = 0) (t : ℝ) :
    k⁻¹ * diagExp t * k = diagExp t ∨ k⁻¹ * diagExp t * k = diagExp (-t) := by
  have h₁ (s : ℝ) : k 0 1 * k 1 1 + k 0 0 * k 1 0 * Real.exp s ^ 2 = 0 := by
    have h := hk s
    rw [geodesic_eq_smul, ← coe_re, coe_smul_eq, num_eq, denom_eq, coe_diagExp_smul, coe_I,
      Complex.div_re, ← add_div, div_eq_zero_iff] at h
    rcases h with h | h
    · simp [-Complex.ofReal_exp] at h
      linear_combination h
    · rw [Complex.normSq_eq_zero, ← coe_I, ← coe_diagExp_smul, ← denom_eq] at h
      exact absurd h (denom_ne_zero _ _)
  have h₂ : k 0 0 * k 1 0 = 0 := by
    have h : k 0 0 * k 1 0 * (Real.exp 1 ^ 2 - 1) = 0 := by
      have h₀ := h₁ 0
      rw [Real.exp_zero] at h₀
      linear_combination h₁ 1 - h₀
    refine (mul_eq_zero.mp h).resolve_right ?_
    nlinarith [Real.one_lt_exp_iff.mpr one_pos]
  have h₃ : k 0 1 * k 1 1 = 0 := by simpa [h₂] using h₁ 0
  have hd := det_eq_one k
  rw [mul_assoc, inv_mul_eq_iff_eq_mul, inv_mul_eq_iff_eq_mul]
  rcases mul_eq_zero.mp h₂ with ha | hc
  · right
    have hb : k 0 1 ≠ 0 := by
      intro hb
      simp [ha, hb] at hd
    have hd : k 1 1 = 0 := (mul_eq_zero.mp h₃).resolve_left hb
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, ha, hd, neg_div, mul_comm]
  · left
    have hd : k 1 1 ≠ 0 := by
      intro hd'
      simp [hc, hd'] at hd
    have hb : k 0 1 = 0 := (mul_eq_zero.mp h₃).resolve_right hd
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, hb, hc, mul_comm]

/-- **Closed geodesics and hyperbolic elements.** The positive periods of the class of a unit
tangent vector `v` in `Γ \ UnitTangent` are the translation lengths of the hyperbolic elements of
`Γ` whose axis contains the geodesic with initial velocity `v`. -/
theorem mem_periods_iff {v : UnitTangent} {t : ℝ} (ht : 0 < t) :
    t ∈ periods (quotientGeodesicFlow Γ) (Quotient.mk _ v) ↔
      ∃ γ ∈ Γ, (γ : GL (Fin 2) ℝ).IsHyperbolic ∧ translationLength γ = t ∧
        ∀ s, (geodesicFlow s v).point ∈ axis γ := by
  obtain ⟨g, rfl⟩ := frame_surjective v
  rw [mem_periods_quotientGeodesicFlow_iff]
  simp only [geodesicFlow_frame_point]
  constructor
  · intro h
    obtain ⟨γ, hγ, hγg⟩ : ∃ γ ∈ Γ, γ = g * diagExp t * g⁻¹ ∨ γ = -(g * diagExp t * g⁻¹) :=
      h.elim (fun h ↦ ⟨_, h, .inl rfl⟩) fun h ↦ ⟨_, h, .inr rfl⟩
    refine ⟨γ, hγ, isHyperbolic_of_eq_conj ht.ne' hγg, ?_, fun s ↦ ?_⟩
    · rw [translationLength_of_eq_conj hγg, abs_of_pos ht]
    · rw [axis_of_eq_conj ht.ne' hγg]
      exact mem_range_self s
  · rintro ⟨γ, hγ, hh, rfl, hs⟩
    obtain ⟨-, h, hγh⟩ := exists_eq_conj_diagExp hh
    set l := translationLength γ
    -- The matrix `h⁻¹ * g` maps the imaginary axis into itself.
    have hk (s : ℝ) : (geodesic (h⁻¹ * g) s).re = 0 := by
      obtain ⟨r, hr⟩ := axis_of_eq_conj ht.ne' hγh ▸ hs s
      rw [geodesic_mul, ← hr, geodesic_eq_smul, inv_smul_smul, re_diagExp_smul, I_re, mul_zero]
    have hc (t : ℝ) : h * diagExp t * h⁻¹ = g * ((h⁻¹ * g)⁻¹ * diagExp t * (h⁻¹ * g)) * g⁻¹ := by
      group
    rw [hc] at hγh
    rcases inv_mul_diagExp_mul_eq hk l with hk' | hk' <;> rw [hk'] at hγh
    · rcases hγh with h₁ | h₁
      · exact .inl (h₁ ▸ hγ)
      · exact .inr (h₁ ▸ hγ)
    · have hi : g * diagExp l * g⁻¹ = (g * diagExp (-l) * g⁻¹)⁻¹ := by
        rw [diagExp_neg]
        group
      rw [hi]
      rcases hγh with h₁ | h₁
      · exact .inl (Γ.inv_mem (h₁ ▸ hγ))
      · refine .inr ?_
        rw [← inv_neg]
        exact Γ.inv_mem (h₁ ▸ hγ)

/-- **Closed geodesics.** Let `c` be a geodesic of the hyperbolic plane, that is, an isometric
embedding of the real line. Some element of `Γ` shifts `c` by the time `t > 0` exactly when the
image of `c` is the axis of a hyperbolic element of `Γ` with translation length `t`. -/
theorem exists_smul_eq_shift_iff {c : ℝ → ℍ} (hc : Isometry c) {t : ℝ} (ht : 0 < t) :
    (∃ γ ∈ Γ, ∀ s, γ • c s = c (s + t)) ↔
      ∃ γ ∈ Γ, (γ : GL (Fin 2) ℝ).IsHyperbolic ∧ translationLength γ = t ∧ axis γ = range c := by
  obtain ⟨g, rfl⟩ := exists_eq_geodesic hc
  have h := mem_periods_iff Γ (v := frame g) ht
  simp only [mem_periods_iff_exists_smul_eq, smul_eq_geodesicFlow_iff,
    geodesicFlow_frame_point] at h
  rw [h]
  exact exists_congr fun γ ↦ and_congr_right fun _ ↦ and_congr_right fun hh ↦
    and_congr_right fun _ ↦ forall_mem_axis_iff hh hc

/-! ### Discrete groups -/

section Discrete

variable [DiscreteTopology Γ]

/-- For a discrete subgroup `Γ` the quotient `Γ \ SL(2, ℝ)` is Hausdorff. -/
instance : T2Space (MulAction.orbitRel.Quotient Γ SL(2, ℝ)) := by
  have : IsClosed (Γ : Set SL(2, ℝ)) := Subgroup.isClosed_of_discreteTopology
  exact t2Space_quotient_mulAction_of_properSMul

/-- For a discrete subgroup `Γ` the quotient `Γ \ UnitTangent` is Hausdorff. -/
instance : T2Space (MulAction.orbitRel.Quotient Γ UnitTangent) := by
  have : IsClosed (Γ : Set SL(2, ℝ)) := Subgroup.isClosed_of_discreteTopology
  exact t2Space_quotient_mulAction_of_properSMul

/-- If `Γ` is discrete, then for every `g` some matrix `g * diagExp t * g⁻¹` is not in `Γ`. -/
theorem exists_conj_diagExp_notMem (g : SL(2, ℝ)) : ∃ t, g * diagExp t * g⁻¹ ∉ Γ := by
  by_contra! h
  have hc : Continuous fun t ↦ g * diagExp t * g⁻¹ := by fun_prop
  obtain ⟨n, hn⟩ := (eventually_eq_of_tendsto (fun n : ℕ ↦ h (1 / (n + 1)))
    ((hc.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat)).exists
  have h₁ : diagExp (1 / (n + 1)) = diagExp 0 := mul_left_cancel (mul_right_cancel hn)
  have h₂ := congrArg translationLength h₁
  rw [translationLength_diagExp, translationLength_diagExp, abs_zero, abs_eq_zero] at h₂
  exact one_div_ne_zero n.cast_add_one_ne_zero h₂

/-- If `Γ` is discrete, then the flow on `Γ \ SL(2, ℝ)` has no fixed points. -/
theorem exists_frameFlow_ne (x : MulAction.orbitRel.Quotient Γ SL(2, ℝ)) :
    ∃ t, frameFlow Γ t x ≠ x := by
  induction x using Quotient.inductionOn with
  | h g =>
    obtain ⟨t, ht⟩ := exists_conj_diagExp_notMem Γ g
    exact ⟨t, (mem_periods_frameFlow_iff Γ).not.mpr ht⟩

/-- If `Γ` is discrete, then the geodesic flow on `Γ \ UnitTangent` has no fixed points. -/
theorem exists_quotientGeodesicFlow_ne (x : MulAction.orbitRel.Quotient Γ UnitTangent) :
    ∃ t, quotientGeodesicFlow Γ t x ≠ x := by
  induction x using Quotient.inductionOn with
  | h v =>
    obtain ⟨g, rfl⟩ := frame_surjective v
    obtain ⟨t, ht⟩ := exists_conj_diagExp_notMem Γ g
    refine ⟨t / 2, fun h ↦ ht ?_⟩
    have hs : g * diagExp t * g⁻¹ = g * diagExp (t / 2) * g⁻¹ * (g * diagExp (t / 2) * g⁻¹) := by
      rw [← add_halves t, diagExp_add, add_halves]
      group
    rw [hs]
    rcases (mem_periods_quotientGeodesicFlow_iff Γ).mp h with h | h
    · exact Γ.mul_mem h h
    · simpa using Γ.mul_mem h h

/-- **Periods.** If `Γ` is discrete, then the times after which the flow on `Γ \ SL(2, ℝ)` returns
to a point `x` form a closed subgroup of `ℝ`, which is equal to `ℤ p` for some `p ≥ 0`. -/
theorem exists_periods_frameFlow_eq (x : MulAction.orbitRel.Quotient Γ SL(2, ℝ)) :
    IsClosed (periods (frameFlow Γ) x : Set ℝ) ∧
      ∃ p : ℝ, 0 ≤ p ∧ periods (frameFlow Γ) x = AddSubgroup.zmultiples p :=
  ⟨isClosed_periods _ x, exists_periods_eq_zmultiples (exists_frameFlow_ne Γ x)⟩

/-- **Periods.** If `Γ` is discrete, then the times after which the geodesic flow on
`Γ \ UnitTangent` returns to a point `x` form a closed subgroup of `ℝ`, which is equal to `ℤ p` for
some `p ≥ 0`. -/
theorem exists_periods_quotientGeodesicFlow_eq (x : MulAction.orbitRel.Quotient Γ UnitTangent) :
    IsClosed (periods (quotientGeodesicFlow Γ) x : Set ℝ) ∧
      ∃ p : ℝ, 0 ≤ p ∧ periods (quotientGeodesicFlow Γ) x = AddSubgroup.zmultiples p :=
  ⟨isClosed_periods _ x, exists_periods_eq_zmultiples (exists_quotientGeodesicFlow_ne Γ x)⟩

/-- **Orbits on `Γ \ SL(2, ℝ)`.** If `Γ` is discrete, then every orbit of the flow on
`Γ \ SL(2, ℝ)` is either injectively parametrized by time, or a circle: there is a least period
`p > 0`, and time induces a closed embedding of `ℝ / ℤ p` onto the orbit. -/
theorem frameFlow_injective_or_exists_circle (x : MulAction.orbitRel.Quotient Γ SL(2, ℝ)) :
    Injective (fun t ↦ frameFlow Γ t x) ∨
      ∃ (p : ℝ) (c : C(AddCircle p, MulAction.orbitRel.Quotient Γ SL(2, ℝ))), 0 < p ∧
        periods (frameFlow Γ) x = AddSubgroup.zmultiples p ∧ IsClosedEmbedding c ∧
        (∀ t : ℝ, c t = frameFlow Γ t x) ∧ range c = (frameFlow Γ).orbit x :=
  injective_or_exists_circle (exists_frameFlow_ne Γ x)

/-- **Orbits on `Γ \ UnitTangent`.** If `Γ` is discrete, then every orbit of the geodesic flow on
`Γ \ UnitTangent` is either injectively parametrized by time, or a circle: there is a least period
`p > 0`, and time induces a closed embedding of `ℝ / ℤ p` onto the orbit. -/
theorem quotientGeodesicFlow_injective_or_exists_circle
    (x : MulAction.orbitRel.Quotient Γ UnitTangent) :
    Injective (fun t ↦ quotientGeodesicFlow Γ t x) ∨
      ∃ (p : ℝ) (c : C(AddCircle p, MulAction.orbitRel.Quotient Γ UnitTangent)), 0 < p ∧
        periods (quotientGeodesicFlow Γ) x = AddSubgroup.zmultiples p ∧ IsClosedEmbedding c ∧
        (∀ t : ℝ, c t = quotientGeodesicFlow Γ t x) ∧
        range c = (quotientGeodesicFlow Γ).orbit x :=
  injective_or_exists_circle (exists_quotientGeodesicFlow_ne Γ x)

end Discrete

end GeodesicFlowSL2
