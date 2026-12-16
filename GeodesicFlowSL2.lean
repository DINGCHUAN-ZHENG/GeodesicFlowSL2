/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import GeodesicFlowSL2.BoundaryCases
public import GeodesicFlowSL2.ModularGroup
public import GeodesicFlowSL2.StableLeaf
public import GeodesicFlowSL2.TangentBundle

/-! # The geodesic flow on quotients of the hyperbolic plane through `SL(2, ℝ)`

This file combines the results of the library for a subgroup `Γ` of `SL(2, ℝ)`. An orbit of a flow
is called closed if it is periodic, that is, if a point of it returns to itself after a positive
time.

* `exists_period_iff_exists_isHyperbolic`: the geodesic flow on `Γ \ UnitTangent` has a closed orbit
  exactly when `Γ` contains a hyperbolic element.
* `geodesic_injective_or_closed`: if `Γ` is discrete, the image in `Γ \ UnitTangent` of the orbit of
  a unit tangent vector `v` is either injectively parametrized by time, or an embedded circle whose
  length is the least translation length of the hyperbolic elements of `Γ` whose axis contains the
  geodesic of `v`.
* `axisLengths_eq_of_isLeast`: in the second case the translation lengths of these elements are the
  positive integral multiples of the least one.

The modules imported here contain the statements for `SL(2, ℝ)` (`UnitTangent`, `Geodesic`,
`Hyperbolic`, `TangentBundle`), the common endpoint lemma (`CommonEndpoint`), the flows on the
quotients (`FlowPeriods`, `QuotientFlow`, `StableLeaf`), the example of the modular group
(`ModularGroup`), and examples which show that the hypotheses are needed (`BoundaryCases`).
-/
@[expose] public section
noncomputable section
namespace GeodesicFlowSL2
open Function Matrix Set Topology UpperHalfPlane
open scoped MatrixGroups

variable (Γ : Subgroup SL(2, ℝ))

/-- The translation lengths of the hyperbolic elements of `Γ` whose axis contains the geodesic with
initial velocity `v`. -/
def axisLengths (v : UnitTangent) : Set ℝ :=
  {l | ∃ γ ∈ Γ, (γ : GL (Fin 2) ℝ).IsHyperbolic ∧ translationLength γ = l ∧
    ∀ s, (geodesicFlow s v).point ∈ axis γ}

/-- A hyperbolic matrix whose axis contains a geodesic has this geodesic as its axis. So
`axisLengths Γ v` consists of the translation lengths of the hyperbolic elements of `Γ` whose axis
is the geodesic with initial velocity `v`. -/
theorem mem_axisLengths_iff {v : UnitTangent} {l : ℝ} : l ∈ axisLengths Γ v ↔
    ∃ γ ∈ Γ, (γ : GL (Fin 2) ℝ).IsHyperbolic ∧ translationLength γ = l ∧
      axis γ = range fun s ↦ (geodesicFlow s v).point :=
  exists_congr fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun hh ↦ and_congr_right fun _ ↦
    forall_mem_axis_iff hh (isometry_geodesicFlow_point v)

/-- The elements of `axisLengths Γ v` are the positive periods of the class of `v`. -/
theorem mem_axisLengths_iff_mem_periods {v : UnitTangent} {l : ℝ} : l ∈ axisLengths Γ v ↔
    0 < l ∧ l ∈ periods (quotientGeodesicFlow Γ) (Quotient.mk _ v) := by
  constructor
  · intro h
    have hl : 0 < l := by
      obtain ⟨γ, -, hh, rfl, -⟩ := h
      exact translationLength_pos hh
    exact ⟨hl, (mem_periods_iff Γ hl).mpr h⟩
  · rintro ⟨hl, h⟩
    exact (mem_periods_iff Γ hl).mp h

/-- The geodesic flow on `Γ \ UnitTangent` has a closed orbit, that is, some point returns to itself
after a positive time, exactly when `Γ` contains a hyperbolic element. This holds for every subgroup
`Γ` of `SL(2, ℝ)`. -/
theorem exists_period_iff_exists_isHyperbolic :
    (∃ (x : MulAction.orbitRel.Quotient Γ UnitTangent) (t : ℝ), 0 < t ∧
      quotientGeodesicFlow Γ t x = x) ↔ ∃ γ ∈ Γ, (γ : GL (Fin 2) ℝ).IsHyperbolic := by
  constructor
  · rintro ⟨x, t, ht, hx⟩
    induction x using Quotient.inductionOn with
    | h v =>
      obtain ⟨γ, hγ, hh, -⟩ := (mem_periods_iff Γ ht).mp hx
      exact ⟨γ, hγ, hh⟩
  · rintro ⟨γ, hγ, hh⟩
    obtain ⟨hl, h, hγh⟩ := exists_eq_conj_diagExp hh
    refine ⟨Quotient.mk _ (frame h), translationLength γ, hl,
      (mem_periods_iff Γ hl).mpr ⟨γ, hγ, hh, rfl, fun s ↦ ?_⟩⟩
    rw [axis_of_eq_conj hl.ne' hγh, geodesicFlow_frame_point]
    exact mem_range_self s

/-- If the periods of the class of `v` are the integral multiples of `p > 0`, then `axisLengths Γ v`
consists of the positive integral multiples of `p`. -/
theorem axisLengths_eq_of_periods_eq {v : UnitTangent} {p : ℝ} (hp : 0 < p)
    (h : periods (quotientGeodesicFlow Γ) (Quotient.mk _ v) = AddSubgroup.zmultiples p) :
    axisLengths Γ v = range fun n : ℕ ↦ (n + 1) * p := by
  ext l
  rw [mem_axisLengths_iff_mem_periods, h, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨hl, n, rfl⟩
    rw [zsmul_eq_mul] at hl
    have hn : 0 < n := by exact_mod_cast (pos_iff_pos_of_mul_pos hl).mpr hp
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨(n - 1).toNat, by omega⟩
    exact ⟨m, by rw [zsmul_eq_mul, Int.cast_add, Int.cast_natCast, Int.cast_one]⟩
  · rintro ⟨n, rfl⟩
    exact ⟨by positivity, n + 1, by rw [zsmul_eq_mul, Int.cast_add, Int.cast_natCast, Int.cast_one]⟩

/-- If the periods of the class of `v` are the integral multiples of `p > 0`, then `p` is the least
element of `axisLengths Γ v`. -/
theorem isLeast_axisLengths {v : UnitTangent} {p : ℝ} (hp : 0 < p)
    (h : periods (quotientGeodesicFlow Γ) (Quotient.mk _ v) = AddSubgroup.zmultiples p) :
    IsLeast (axisLengths Γ v) p := by
  rw [axisLengths_eq_of_periods_eq Γ hp h]
  refine ⟨⟨0, by simp⟩, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact le_mul_of_one_le_left hp.le (by simp)

/-- **Orbits of the geodesic flow for a discrete group.** Let `Γ` be a discrete subgroup of
`SL(2, ℝ)`, and let `v` be a unit tangent vector of the hyperbolic plane. One of the following two
cases occurs. They exclude each other, since `axisLengths Γ v` is empty in the first case only.

* No hyperbolic element of `Γ` has an axis containing the geodesic of `v`, and time parametrizes the
  orbit of the class of `v` in `Γ \ UnitTangent` injectively.
* Among the translation lengths of the hyperbolic elements of `Γ` whose axis contains the geodesic
  of `v` there is a least one `p > 0`, and time induces a closed embedding of the circle `ℝ / ℤ p`
  in `Γ \ UnitTangent` whose image is the orbit of the class of `v`. -/
theorem geodesic_injective_or_closed [DiscreteTopology Γ] (v : UnitTangent) :
    (axisLengths Γ v = ∅ ∧ Injective fun t ↦ quotientGeodesicFlow Γ t (Quotient.mk _ v)) ∨
      ∃ p : ℝ, 0 < p ∧ IsLeast (axisLengths Γ v) p ∧
        ∃ c : C(AddCircle p, MulAction.orbitRel.Quotient Γ UnitTangent), IsClosedEmbedding c ∧
          (∀ t : ℝ, c t = quotientGeodesicFlow Γ t (Quotient.mk _ v)) ∧
          range c = (quotientGeodesicFlow Γ).orbit (Quotient.mk _ v) := by
  rcases quotientGeodesicFlow_injective_or_exists_circle Γ (Quotient.mk _ v) with
    h | ⟨p, c, hp, hc, hce, hct, hcr⟩
  · refine .inl ⟨eq_empty_of_forall_notMem fun t ht ↦ ?_, h⟩
    obtain ⟨ht₀, ht⟩ := (mem_axisLengths_iff_mem_periods Γ).mp ht
    rw [injective_flow_iff.mp h, AddSubgroup.mem_bot] at ht
    exact ht₀.ne' ht
  · exact .inr ⟨p, hp, isLeast_axisLengths Γ hp hc, c, hce, hct, hcr⟩

/-- **The translation lengths along a closed geodesic.** Let `Γ` be a discrete subgroup of
`SL(2, ℝ)`. If `p` is the least translation length of the hyperbolic elements of `Γ` whose axis
contains the geodesic of `v`, then the translation lengths of these elements are `p`, `2 * p`,
`3 * p`, ... -/
theorem axisLengths_eq_of_isLeast [DiscreteTopology Γ] {v : UnitTangent} {p : ℝ}
    (hp : IsLeast (axisLengths Γ v) p) : axisLengths Γ v = range fun n : ℕ ↦ (n + 1) * p := by
  obtain ⟨-, q, hq, h⟩ := exists_periods_quotientGeodesicFlow_eq Γ (Quotient.mk _ v)
  obtain ⟨hp₀, hp₁⟩ := (mem_axisLengths_iff_mem_periods Γ).mp hp.1
  have hq₀ : 0 < q := hq.lt_of_ne <| by
    rintro rfl
    rw [h, AddSubgroup.zmultiples_zero_eq_bot, AddSubgroup.mem_bot] at hp₁
    exact hp₀.ne' hp₁
  rw [hp.unique (isLeast_axisLengths Γ hq₀ h), axisLengths_eq_of_periods_eq Γ hq₀ h]

end GeodesicFlowSL2
