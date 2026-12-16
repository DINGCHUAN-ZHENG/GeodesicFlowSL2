/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import GeodesicFlowSL2.Geodesic
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-! # Comparison with Mathlib's tangent bundle

Mathlib equips the upper half-plane with a complex manifold structure. We identify `UnitTangent`
with a closed subset of the tangent bundle `TangentBundle 𝓘(ℂ) ℍ`.

* `UnitTangent.isClosedEmbedding_toTangentBundle`: the map `v ↦ ⟨v.point, v.vector⟩` is a closed
  embedding, and its image consists of the tangent vectors `⟨z, v⟩` with `‖v‖ = im z`.
* `UnitTangent.tangentMap_smul`: the action of `g : SL(2, ℝ)` on `UnitTangent` is the tangent map
  of `z ↦ g • z`.
* `hasMFDerivAt_geodesic`: the manifold derivative of a geodesic.
-/
@[expose] public section
noncomputable section
namespace GeodesicFlowSL2
open Bundle Function Matrix Set Topology UpperHalfPlane
open scoped Manifold MatrixGroups

/-- The derivative at `z` of the Möbius transformation of `g`, as a map of complex manifolds, is
multiplication by `1 / (c z + d) ^ 2`. -/
theorem hasMFDerivAt_smul (g : SL(2, ℝ)) (z : ℍ) :
    HasMFDerivAt 𝓘(ℂ) 𝓘(ℂ) (fun w : ℍ ↦ g • w) z
      (ContinuousLinearMap.toSpanSingleton ℂ (1 / denom g z ^ 2)) := by
  refine ⟨(continuous_const_smul g).continuousAt, ?_⟩
  have h : HasFDerivAt (fun z ↦ (↑((g : GL (Fin 2) ℝ) • ofComplex z) : ℂ))
      (ContinuousLinearMap.toSpanSingleton ℂ (1 / denom g z ^ 2)) (z : ℂ) := by
    simpa using (hasStrictDerivAt_smul (g := g) (by simp) z).hasDerivAt.hasFDerivAt
  simp only [writtenInExtChartAt, extChartAt, mfld_simps]
  exact h.hasFDerivWithinAt

/-- A curve in the upper half-plane with velocity `v` in the coordinate `ℂ` has velocity `v` as a
curve in the manifold `ℍ`. -/
theorem hasMFDerivAt_of_hasDerivAt {c : ℝ → ℍ} {v : ℂ} {t : ℝ}
    (hc : HasDerivAt (fun s ↦ (c s : ℂ)) v t) :
    HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, ℂ) c t (ContinuousLinearMap.toSpanSingleton ℝ v) := by
  refine ⟨isEmbedding_coe.continuousAt_iff.mpr hc.continuousAt, ?_⟩
  simp only [writtenInExtChartAt, extChartAt, mfld_simps]
  exact hc.hasFDerivAt.hasFDerivWithinAt

/-- The velocity of `geodesic g` at time `t`, as a curve in the manifold `ℍ`, is the vector of
`frame (g * diagExp t)`. -/
theorem hasMFDerivAt_geodesic (g : SL(2, ℝ)) (t : ℝ) :
    HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, ℂ) (geodesic g) t
      (ContinuousLinearMap.toSpanSingleton ℝ (frame (g * diagExp t)).vector) :=
  hasMFDerivAt_of_hasDerivAt (hasDerivAt_geodesic g t)

/-- The tangent bundle of the upper half-plane is openly embedded in `ℍ × ℂ` by the base point and
the coordinate of the tangent vector. -/
theorem isOpenEmbedding_tangentBundle :
    IsOpenEmbedding fun p : TangentBundle 𝓘(ℂ) ℍ ↦ ((p.1, p.2) : ℍ × ℂ) := by
  have hs : (trivializationAt ℂ (TangentSpace 𝓘(ℂ) : ℍ → Type) I).toOpenPartialHomeomorph.source =
      univ := eq_univ_of_forall fun _ ↦ mem_univ _
  convert! OpenPartialHomeomorph.isOpenEmbedding _ hs using 1
  funext p
  exact Prod.ext rfl (tangentCoordChange_self (I := 𝓘(ℂ)) (x := p.1) (z := p.1) (v := p.2)
    (mem_extChartAt_source p.1)).symm

namespace UnitTangent

/-- A unit tangent vector as an element of Mathlib's tangent bundle of the upper half-plane. -/
def toTangentBundle (v : UnitTangent) : TangentBundle 𝓘(ℂ) ℍ := ⟨v.point, v.vector⟩

/-- The image of `UnitTangent` in the tangent bundle. -/
theorem range_toTangentBundle : range toTangentBundle =
    {p : TangentBundle 𝓘(ℂ) ℍ | ‖((p.1, p.2) : ℍ × ℂ).2‖ = p.1.im} := by
  ext p
  constructor
  · rintro ⟨v, rfl⟩
    exact v.norm_vector
  · intro hp
    exact ⟨⟨p.1, p.2, hp⟩, rfl⟩

/-- `UnitTangent` is a closed subspace of the tangent bundle of the upper half-plane. -/
theorem isClosedEmbedding_toTangentBundle : IsClosedEmbedding toTangentBundle where
  toIsEmbedding := isOpenEmbedding_tangentBundle.isEmbedding.of_comp_iff.mp isEmbedding_prodMk
  isClosed_range := by
    rw [range_toTangentBundle]
    have h := isOpenEmbedding_tangentBundle.continuous
    exact isClosed_eq (continuous_snd.comp h).norm
      (UpperHalfPlane.continuous_im.comp (continuous_fst.comp h))

/-- The action of `SL(2, ℝ)` on `UnitTangent` is the action by tangent maps. -/
theorem tangentMap_smul (g : SL(2, ℝ)) (v : UnitTangent) :
    tangentMap 𝓘(ℂ) 𝓘(ℂ) (fun z : ℍ ↦ g • z) v.toTangentBundle = (g • v).toTangentBundle := by
  have h : mfderiv 𝓘(ℂ) 𝓘(ℂ) (fun w : ℍ ↦ g • w) v.point v.vector = (g • v).vector := by
    rw [(hasMFDerivAt_smul g v.point).mfderiv, smul_vector, div_eq_mul_one_div]
    rfl
  exact congrArg (TotalSpace.mk (g • v.point)) h

end UnitTangent

end GeodesicFlowSL2
