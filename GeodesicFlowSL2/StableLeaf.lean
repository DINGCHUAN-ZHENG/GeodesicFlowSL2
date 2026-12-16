/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import GeodesicFlowSL2.QuotientFlow

/-! # Stable leaves of closed orbits

Right multiplication by `unipotent u` defines the horocycle flow on `Γ \ SL(2, ℝ)`. The geodesics
`geodesic (g * unipotent u)` and `geodesic g` are asymptotic for `t → ∞`
(`tendsto_dist_geodesic_mul_unipotent`), so the union `stableLeaf Γ x` of the horocycles through the
orbit of `x` is the (weak) stable leaf of this orbit. For `t → -∞` the two geodesics are not
asymptotic if `u ≠ 0` (`not_tendsto_dist_geodesic_mul_unipotent_atBot`).

For a discrete group `Γ` we show, on `Γ \ SL(2, ℝ)`:

* `exists_cylinder`: the stable leaf of a closed orbit with least period `p > 0` is the image of an
  injective continuous map from the cylinder `(ℝ / ℤ p) × ℝ`;
* `disjoint_stableLeaf`: the stable leaves of two different closed orbits are disjoint.

Both follow from `horocycleFlow_frameFlow_eq_iff`, an application of `eq_zero_of_conj_mem`.
-/
@[expose] public section
noncomputable section
namespace GeodesicFlowSL2
open Filter Function Matrix Set Topology UpperHalfPlane
open scoped MatrixGroups

/-! ### The horocycle flow -/

/-- The flow `g ↦ g * unipotent u` on `SL(2, ℝ)`. -/
def rightUnipotentFlow : Flow ℝ SL(2, ℝ) where
  toFun u g := g * unipotent u
  cont' := by
    change Continuous fun p : ℝ × SL(2, ℝ) ↦ p.2 * unipotent p.1
    fun_prop
  map_add' u v g := by rw [add_comm, unipotent_add, mul_assoc]
  map_zero' g := by rw [unipotent_zero, mul_one]

variable (Γ : Subgroup SL(2, ℝ))

/-- The horocycle flow `Γ g ↦ Γ g (unipotent u)` on `Γ \ SL(2, ℝ)`. -/
def horocycleFlow : Flow ℝ (MulAction.orbitRel.Quotient Γ SL(2, ℝ)) :=
  orbitQuotientFlow rightUnipotentFlow fun u γ g ↦ mul_assoc (γ : SL(2, ℝ)) g (unipotent u)

/-- The horocycle flow in terms of representatives. -/
@[simp]
theorem horocycleFlow_mk (u : ℝ) (g : SL(2, ℝ)) :
    horocycleFlow Γ u (Quotient.mk _ g) = Quotient.mk _ (g * unipotent u) := rfl

/-- The flow by `diagExp t` contracts the horocycles by the factor `exp (-t)`. -/
theorem frameFlow_horocycleFlow (t u : ℝ) (x : MulAction.orbitRel.Quotient Γ SL(2, ℝ)) :
    frameFlow Γ t (horocycleFlow Γ u x) =
      horocycleFlow Γ (Real.exp (-t) * u) (frameFlow Γ t x) := by
  induction x using Quotient.inductionOn with
  | h g =>
    rw [horocycleFlow_mk, frameFlow_mk, frameFlow_mk, horocycleFlow_mk, mul_assoc, mul_assoc,
      unipotent_mul_diagExp]

/-- Two geodesics whose matrices differ by a unipotent factor are asymptotic: their distance at time
`t` tends to `0` for `t → ∞`. -/
theorem tendsto_dist_geodesic_mul_unipotent (g : SL(2, ℝ)) (u : ℝ) :
    Tendsto (fun t ↦ dist (geodesic (g * unipotent u) t) (geodesic g t)) atTop (𝓝 0) := by
  have h (t : ℝ) : dist (geodesic (g * unipotent u) t) (geodesic g t) =
      dist (unipotent (Real.exp (-t) * u) • I) I := by
    rw [geodesic, geodesic, mul_assoc, unipotent_mul_diagExp, ← mul_assoc, mul_smul _ _ I,
      dist_smul]
  have h₂ : Tendsto (fun t : ℝ ↦ Real.exp (-t) * u) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero).mul_const u
  have hc : Continuous fun v : ℝ ↦ dist (unipotent v • I) I := by fun_prop
  have h₃ := (hc.tendsto 0).comp h₂
  rw [unipotent_zero, one_smul, dist_self] at h₃
  exact h₃.congr fun t ↦ (h t).symm

/-- The distance at time `t` of two geodesics whose matrices differ by a unipotent factor. -/
theorem cosh_dist_geodesic_mul_unipotent (g : SL(2, ℝ)) (t u : ℝ) :
    Real.cosh (dist (geodesic (g * unipotent u) t) (geodesic g t)) =
      1 + (Real.exp (-t) * u) ^ 2 / 2 := by
  rw [geodesic, geodesic, mul_assoc, unipotent_mul_diagExp, ← mul_assoc, mul_smul _ _ I, dist_smul,
    dist_comm]
  have h := two_mul_cosh_dist_I_smul_I (unipotent (Real.exp (-t) * u))
  rw [unipotent_zero_zero, unipotent_zero_one, unipotent_one_zero, unipotent_one_one] at h
  linear_combination h / 2

/-- Two geodesics whose matrices differ by the factor `unipotent u` with `u ≠ 0` are not asymptotic
for `t → -∞`. -/
theorem not_tendsto_dist_geodesic_mul_unipotent_atBot (g : SL(2, ℝ)) {u : ℝ} (hu : u ≠ 0) :
    ¬Tendsto (fun t ↦ dist (geodesic (g * unipotent u) t) (geodesic g t)) atBot (𝓝 0) := by
  intro h
  have h₁ := (Real.continuous_cosh.tendsto 0).comp h
  have h₂ : ∀ᶠ t : ℝ in atBot, 1 + u ^ 2 / 2 ≤
      (Real.cosh ∘ fun t ↦ dist (geodesic (g * unipotent u) t) (geodesic g t)) t := by
    filter_upwards [eventually_le_atBot 0] with t ht
    rw [Function.comp_apply, cosh_dist_geodesic_mul_unipotent, mul_pow]
    have : 1 ≤ Real.exp (-t) ^ 2 := one_le_pow₀ (Real.one_le_exp (neg_nonneg.mpr ht))
    nlinarith [sq_nonneg u]
  have h₃ := ge_of_tendsto h₁ h₂
  rw [Real.cosh_zero] at h₃
  have : 0 < u ^ 2 := by positivity
  linarith

/-! ### Stable leaves -/

/-- The stable leaf of the orbit of `x`: the union of the horocycles through the points of the orbit
of `x`. -/
def stableLeaf (x : MulAction.orbitRel.Quotient Γ SL(2, ℝ)) :
    Set (MulAction.orbitRel.Quotient Γ SL(2, ℝ)) :=
  range fun p : ℝ × ℝ ↦ horocycleFlow Γ p.2 (frameFlow Γ p.1 x)

/-- The stable leaf contains the orbit. -/
theorem orbit_subset_stableLeaf (x : MulAction.orbitRel.Quotient Γ SL(2, ℝ)) :
    (frameFlow Γ).orbit x ⊆ stableLeaf Γ x := by
  rintro _ ⟨t, rfl⟩
  exact ⟨(t, 0), (horocycleFlow Γ).map_zero_apply _⟩

variable {Γ}

/-- Conjugates of `diagExp q` by `diagExp s * unipotent w`. -/
theorem conj_diagExp_mul_unipotent (q s w : ℝ) :
    diagExp s * unipotent w * diagExp q * (diagExp s * unipotent w)⁻¹ =
      diagExp q * unipotent ((Real.exp (-q) - 1) * (Real.exp s * w)) := by
  rw [mul_inv_eq_iff_eq_mul, diagExp_mul_unipotent s w]
  set z := Real.exp s * w
  have h : unipotent (Real.exp (-q) * z) = unipotent ((Real.exp (-q) - 1) * z) * unipotent z := by
    rw [← unipotent_add, sub_one_mul, sub_add_cancel]
  rw [mul_assoc, diagExp_comm, ← mul_assoc, unipotent_mul_diagExp, h]
  simp only [mul_assoc]

/-- Let `Γ` be discrete, and let `x` and `y` have periods different from `0`. Points on the
horocycles through the orbits of `x` and `y` agree only if they have the same horocycle parameter
and lie on the horocycle through the same point of a common orbit. -/
theorem horocycleFlow_frameFlow_eq_iff [DiscreteTopology Γ]
    {x y : MulAction.orbitRel.Quotient Γ SL(2, ℝ)} {p q : ℝ} (hp : p ≠ 0) (hq : q ≠ 0)
    (hx : p ∈ periods (frameFlow Γ) x) (hy : q ∈ periods (frameFlow Γ) y) {s t u v : ℝ} :
    horocycleFlow Γ u (frameFlow Γ s x) = horocycleFlow Γ v (frameFlow Γ t y) ↔
      u = v ∧ frameFlow Γ s x = frameFlow Γ t y := by
  refine ⟨fun h ↦ ?_, fun ⟨h₁, h₂⟩ ↦ by rw [h₁, h₂]⟩
  suffices u = v by
    subst this
    exact ⟨rfl, ((horocycleFlow Γ).toHomeomorph u).injective h⟩
  induction x using Quotient.inductionOn with
  | h f =>
    induction y using Quotient.inductionOn with
    | h f' =>
      rw [mem_periods_frameFlow_iff] at hx hy
      rw [frameFlow_mk, frameFlow_mk, horocycleFlow_mk, horocycleFlow_mk, mk_eq_mk_iff] at h
      -- Conjugating the period of `y` gives an element fixing the endpoint of the orbit of `x`.
      have h₁ := Γ.mul_mem (Γ.mul_mem h hy) (Γ.inv_mem h)
      have h₂ : f * diagExp s * unipotent u * (f' * diagExp t * unipotent v)⁻¹ *
          (f' * diagExp q * f'⁻¹) * (f * diagExp s * unipotent u *
            (f' * diagExp t * unipotent v)⁻¹)⁻¹ =
          f * (diagExp q * unipotent ((Real.exp (-q) - 1) * (Real.exp s * (u - v)))) * f⁻¹ := by
        rw [← conj_diagExp_mul_unipotent, sub_eq_add_neg, unipotent_add, unipotent_neg]
        have h₃ : (diagExp t)⁻¹ * diagExp q * diagExp t = diagExp q := by
          rw [mul_assoc, diagExp_comm, inv_mul_cancel_left]
        nth_rw 2 [← h₃]
        group
      rw [h₂] at h₁
      have h₄ := eq_zero_of_conj_mem hp hx h₁
      have h₅ : Real.exp (-q) - 1 ≠ 0 := by
        rw [sub_ne_zero, Ne, Real.exp_eq_one_iff, neg_eq_zero]
        exact hq
      exact sub_eq_zero.mp (((mul_eq_zero.mp h₄).resolve_left h₅ |> mul_eq_zero.mp).resolve_left
        (Real.exp_pos s).ne')

/-- **The stable leaf of a closed orbit is a cylinder.** If `Γ` is discrete and `x` has the least
period `p > 0`, then the stable leaf of the orbit of `x` is the image of an injective continuous map
from `(ℝ / ℤ p) × ℝ`, given by the time and the horocycle parameter. -/
theorem exists_cylinder [DiscreteTopology Γ] {x : MulAction.orbitRel.Quotient Γ SL(2, ℝ)} {p : ℝ}
    (hp : 0 < p) (hx : periods (frameFlow Γ) x = AddSubgroup.zmultiples p) :
    ∃ C : C(AddCircle p × ℝ, MulAction.orbitRel.Quotient Γ SL(2, ℝ)), Injective C ∧
      (∀ t u : ℝ, C (t, u) = horocycleFlow Γ u (frameFlow Γ t x)) ∧ range C = stableLeaf Γ x := by
  have hpx : p ∈ periods (frameFlow Γ) x := hx ▸ AddSubgroup.mem_zmultiples p
  refine ⟨⟨fun z ↦ horocycleFlow Γ z.2 (orbitCircle hpx z.1), by fun_prop⟩, ?_, fun _ _ ↦ rfl, ?_⟩
  · rintro ⟨a, u⟩ ⟨b, v⟩ h
    induction a using QuotientAddGroup.induction_on with
    | H s =>
      induction b using QuotientAddGroup.induction_on with
      | H t =>
        obtain ⟨huv, hst⟩ := (horocycleFlow_frameFlow_eq_iff hp.ne' hp.ne' hpx hpx).mp h
        exact Prod.ext (injective_orbitCircle hx hpx hst) huv
  · ext y
    constructor
    · rintro ⟨⟨a, u⟩, rfl⟩
      induction a using QuotientAddGroup.induction_on with
      | H t => exact ⟨(t, u), rfl⟩
    · rintro ⟨⟨t, u⟩, rfl⟩
      exact ⟨((t : AddCircle p), u), rfl⟩

/-- **Stable leaves of different closed orbits are disjoint.** Here `Γ` is discrete, and `x` and `y`
are points with periods different from `0` which lie on different orbits. -/
theorem disjoint_stableLeaf [DiscreteTopology Γ] {x y : MulAction.orbitRel.Quotient Γ SL(2, ℝ)}
    {p q : ℝ} (hp : p ≠ 0) (hq : q ≠ 0) (hx : p ∈ periods (frameFlow Γ) x)
    (hy : q ∈ periods (frameFlow Γ) y) (hxy : (frameFlow Γ).orbit x ≠ (frameFlow Γ).orbit y) :
    Disjoint (stableLeaf Γ x) (stableLeaf Γ y) := by
  rw [Set.disjoint_left]
  rintro _ ⟨⟨s, u⟩, rfl⟩ ⟨⟨t, v⟩, h⟩
  obtain ⟨-, hst⟩ := (horocycleFlow_frameFlow_eq_iff hq hp hy hx).mp h
  exact hxy (orbit_eq_orbit_of_flow_eq hst.symm)

end GeodesicFlowSL2
