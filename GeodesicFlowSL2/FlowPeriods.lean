/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import Mathlib.Dynamics.Flow
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete
public import Mathlib.Topology.Instances.AddCircle.Real

/-! # Periods and orbits of a real flow

Elementary facts on a continuous flow `φ : Flow ℝ X`. An orbit is called closed if it is periodic,
that is, if a point of it returns to itself after a positive time.

* `periods φ x` is the group of times `t` with `φ t x = x`.
* If `X` is Hausdorff and `x` is not a fixed point, then `periods φ x` is `ℤ p` for some `p ≥ 0`.
  Either the orbit map `t ↦ φ t x` is injective, or it induces a closed embedding of the circle
  `ℝ / ℤ p` whose image is the orbit of `x`.
* `orbitQuotientFlow` : a flow commuting with the action of a group `Γ` descends to the orbit
  space of `Γ`.
-/
@[expose] public section
noncomputable section
namespace GeodesicFlowSL2
open Function Set Topology

variable {X : Type*} [TopologicalSpace X]

/-! ### The group of periods -/

/-- The times `t : ℝ` with `φ t x = x`, as an additive subgroup of `ℝ`. -/
def periods (φ : Flow ℝ X) (x : X) : AddSubgroup ℝ where
  carrier := {t | φ t x = x}
  zero_mem' := φ.map_zero_apply x
  add_mem' {s t} hs ht := by
    change φ (s + t) x = x
    rw [φ.map_add, show φ t x = x from ht]
    exact hs
  neg_mem' {t} ht := by
    change φ (-t) x = x
    nth_rw 1 [← show φ t x = x from ht]
    rw [← φ.map_add, neg_add_cancel, φ.map_zero_apply]

/-- Membership in the group of periods. -/
theorem mem_periods {φ : Flow ℝ X} {x : X} {t : ℝ} : t ∈ periods φ x ↔ φ t x = x := Iff.rfl

/-- Two times lead to the same point of the orbit of `x` exactly when they differ by a period. -/
theorem flow_eq_flow_iff {φ : Flow ℝ X} {x : X} {s t : ℝ} :
    φ s x = φ t x ↔ s - t ∈ periods φ x := by
  rw [mem_periods, sub_eq_neg_add, φ.map_add]
  constructor
  · intro h
    rw [h, ← φ.map_add, neg_add_cancel, φ.map_zero_apply]
  · intro h
    have h' := congrArg (φ t) h
    rwa [← φ.map_add, add_neg_cancel, φ.map_zero_apply] at h'

/-- Two orbits with a common point are equal. -/
theorem orbit_eq_orbit_of_flow_eq {φ : Flow ℝ X} {x y : X} {s t : ℝ} (h : φ s x = φ t y) :
    φ.orbit x = φ.orbit y := by
  let _ := φ.toAddAction
  exact (AddAction.orbit_vadd s x).symm.trans ((congrArg _ h).trans (AddAction.orbit_vadd t y))

/-- The orbit map of `x` is injective exactly when `0` is the only period. -/
theorem injective_flow_iff {φ : Flow ℝ X} {x : X} :
    Injective (fun t ↦ φ t x) ↔ periods φ x = ⊥ := by
  rw [AddSubgroup.eq_bot_iff_forall]
  constructor
  · intro h t ht
    exact h (ht.trans (φ.map_zero_apply x).symm)
  · intro h s t hst
    exact sub_eq_zero.mp (h _ (flow_eq_flow_iff.mp hst))

/-- In a Hausdorff space the periods of a point form a closed subgroup. -/
theorem isClosed_periods [T2Space X] (φ : Flow ℝ X) (x : X) :
    IsClosed (periods φ x : Set ℝ) :=
  isClosed_eq (φ.continuous continuous_id continuous_const) continuous_const

/-- In a Hausdorff space the periods of a point which is not fixed by the flow are the integral
multiples of one number `p ≥ 0`. -/
theorem exists_periods_eq_zmultiples [T2Space X] {φ : Flow ℝ X} {x : X} (hx : ∃ t, φ t x ≠ x) :
    ∃ p : ℝ, 0 ≤ p ∧ periods φ x = AddSubgroup.zmultiples p := by
  have hd : ¬Dense (periods φ x : Set ℝ) := by
    intro hd
    obtain ⟨t, ht⟩ := hx
    apply ht
    have : t ∈ (periods φ x : Set ℝ) := by
      rw [← (isClosed_periods φ x).closure_eq, hd.closure_eq]
      trivial
    exact this
  obtain ⟨p, hp⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq _).mp
    ((periods φ x).dense_or_isCyclic.resolve_left hd)
  refine ⟨|p|, abs_nonneg p, ?_⟩
  rcases abs_choice p with h | h <;> simp [h, hp]

/-! ### Closed orbits -/

/-- A period `p` of `x` turns the orbit map of `x` into a continuous map on the circle `ℝ / ℤ p`. -/
def orbitCircle {φ : Flow ℝ X} {x : X} {p : ℝ} (hp : p ∈ periods φ x) : C(AddCircle p, X) where
  toFun := Periodic.lift (f := fun t ↦ φ t x) fun t ↦ by
    rw [flow_eq_flow_iff, add_sub_cancel_left]
    exact hp
  continuous_toFun := Continuous.quotient_lift (φ.continuous continuous_id continuous_const) _

/-- The value of `orbitCircle` at the class of the time `t`. -/
@[simp]
theorem orbitCircle_coe {φ : Flow ℝ X} {x : X} {p : ℝ} (hp : p ∈ periods φ x) (t : ℝ) :
    orbitCircle hp (t : AddCircle p) = φ t x := rfl

/-- The circle parametrizes the whole orbit. -/
theorem range_orbitCircle {φ : Flow ℝ X} {x : X} {p : ℝ} (hp : p ∈ periods φ x) :
    range (orbitCircle hp) = φ.orbit x := by
  rw [Flow.orbit_eq_range]
  ext y
  constructor
  · rintro ⟨c, rfl⟩
    induction c using QuotientAddGroup.induction_on with
    | H t => exact ⟨t, rfl⟩
  · rintro ⟨t, rfl⟩
    exact ⟨(t : AddCircle p), rfl⟩

/-- If `p` generates the group of periods of `x`, the map from the circle `ℝ / ℤ p` is injective. -/
theorem injective_orbitCircle {φ : Flow ℝ X} {x : X} {p : ℝ}
    (h : periods φ x = AddSubgroup.zmultiples p) (hp : p ∈ periods φ x) :
    Injective (orbitCircle hp) := by
  intro a b hab
  induction a using QuotientAddGroup.induction_on with
  | H s =>
    induction b using QuotientAddGroup.induction_on with
    | H t =>
      have hst : s - t ∈ periods φ x := flow_eq_flow_iff.mp hab
      rw [h] at hst
      rw [eq_comm, QuotientAddGroup.eq, neg_add_eq_sub]
      exact hst

/-- In a Hausdorff space a periodic orbit of least period `p > 0` is an embedded circle. -/
theorem isClosedEmbedding_orbitCircle [T2Space X] {φ : Flow ℝ X} {x : X} {p : ℝ} (hp0 : 0 < p)
    (h : periods φ x = AddSubgroup.zmultiples p) (hp : p ∈ periods φ x) :
    IsClosedEmbedding (orbitCircle hp) := by
  have : Fact (0 < p) := ⟨hp0⟩
  exact (orbitCircle hp).continuous.isClosedEmbedding (injective_orbitCircle h hp)

/-- **Dichotomy for orbits.** In a Hausdorff space, the orbit of a point which is not fixed by the
flow is either injectively parametrized by time, or a circle embedded by the time parameter. -/
theorem injective_or_exists_circle [T2Space X] {φ : Flow ℝ X} {x : X} (hx : ∃ t, φ t x ≠ x) :
    Injective (fun t ↦ φ t x) ∨
      ∃ (p : ℝ) (c : C(AddCircle p, X)), 0 < p ∧ periods φ x = AddSubgroup.zmultiples p ∧
        IsClosedEmbedding c ∧ (∀ t : ℝ, c t = φ t x) ∧ range c = φ.orbit x := by
  obtain ⟨p, hp0, h⟩ := exists_periods_eq_zmultiples hx
  rcases hp0.eq_or_lt with rfl | hp0
  · left
    rw [injective_flow_iff, h, AddSubgroup.zmultiples_zero_eq_bot]
  · right
    have hp : p ∈ periods φ x := h ▸ AddSubgroup.mem_zmultiples p
    exact ⟨p, orbitCircle hp, hp0, h, isClosedEmbedding_orbitCircle hp0 h hp, fun _ ↦ rfl,
      range_orbitCircle hp⟩

/-! ### Flows on orbit spaces -/

section Quotient

variable {Γ : Type*} [Group Γ] [MulAction Γ X] [ContinuousConstSMul Γ X]

/-- A flow commuting with the action of a group `Γ` descends to the orbit space of `Γ`. -/
def orbitQuotientFlow (φ : Flow ℝ X) (h : ∀ (t : ℝ) (γ : Γ) (x : X), φ t (γ • x) = γ • φ t x) :
    Flow ℝ (MulAction.orbitRel.Quotient Γ X) where
  toFun t := Quotient.map (φ t) fun _ y ⟨γ, hγ⟩ ↦ ⟨γ, by
    change γ • φ t y = _
    rw [← h]
    exact congrArg (φ t) hγ⟩
  cont' := by
    have hq : IsOpenQuotientMap (Prod.map (id : ℝ → ℝ) (Quotient.mk (MulAction.orbitRel Γ X))) :=
      IsOpenQuotientMap.id.prodMap MulAction.isOpenQuotientMap_quotientMk
    rw [← hq.continuous_comp_iff]
    exact continuous_quotient_mk'.comp φ.cont'
  map_add' s t x := by
    induction x using Quotient.inductionOn with
    | h x => exact congrArg _ (φ.map_add s t x)
  map_zero' x := by
    induction x using Quotient.inductionOn with
    | h x => exact congrArg _ (φ.map_zero_apply x)

/-- The flow on the orbit space in terms of representatives. -/
@[simp]
theorem orbitQuotientFlow_mk (φ : Flow ℝ X)
    (h : ∀ (t : ℝ) (γ : Γ) (x : X), φ t (γ • x) = γ • φ t x) (t : ℝ) (x : X) :
    orbitQuotientFlow φ h t (Quotient.mk _ x) = Quotient.mk _ (φ t x) := rfl

end Quotient

end GeodesicFlowSL2
