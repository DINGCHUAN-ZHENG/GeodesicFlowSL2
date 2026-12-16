# GeodesicFlowSL2

The geodesic flow of the hyperbolic plane and of its quotients by subgroups of SL(2, ℝ), in terms of matrices. The library proves in Lean 4 with Mathlib that the unit tangent vectors of the upper half-plane form a homogeneous space homeomorphic to PSL(2, ℝ), that right multiplication by diagonal matrices is the geodesic flow, and that for every discrete subgroup Γ each orbit of the flow on the quotient of the unit tangent vectors by Γ is either injective or an embedded circle, whose length is a translation length of a hyperbolic element of Γ.

## Notation

Write ℍ for the upper half-plane with Mathlib's hyperbolic distance, and

$$
a_t=\begin{pmatrix}e^{t/2}&0\\0&e^{-t/2}\end{pmatrix},\qquad
n_u=\begin{pmatrix}1&u\\0&1\end{pmatrix}.
$$

In Lean these are `diagExp t` and `unipotent u`. The type `UnitTangent` consists of the pairs (z, v) with z ∈ ℍ, v ∈ ℂ and |v| = im z, that is, of the tangent vectors of hyperbolic length one. It is denoted by T below. A matrix g with rows (a, b) and (c, d) acts on it by g(z, v) = (gz, v/(cz+d)²). The vector `frame g` is the image under g of the vertical vector (i, i), and `geodesic g t` is the point g a_t i.

## What is proved

**Unit tangent vectors.** The action above is the action by derivatives (`hasDerivAt_smul`). The map g ↦ `frame g` from SL(2, ℝ) to T is continuous, equivariant, surjective and proper (`frame_surjective`, `isProperMap_frame`), and two matrices have the same image exactly when they agree up to sign (`frame_eq_frame_iff`). It induces a homeomorphism PSL(2, ℝ) ≃ₜ T (`pslHomeomorph`). For every subgroup Γ it induces a quotient map Γ\SL(2, ℝ) → Γ\T (`isQuotientMap_quotientFrame`), which is injective exactly when −1 ∈ Γ (`injective_quotientFrame_iff`), and in this case is a homeomorphism (`quotientHomeomorph`).

**Geodesics.** For every g ∈ SL(2, ℝ) the curve t ↦ g a_t i is an isometric embedding ℝ → ℍ, and its derivative at time t is the vector of `frame (g * diagExp t)` (`isometry_geodesic`, `hasDerivAt_geodesic`). Conversely, every isometric embedding ℝ → ℍ has this form (`exists_eq_geodesic`). For two different points p and q there is exactly one isometric embedding c : ℝ → ℍ with c(0) = p and c(d(p, q)) = q (`existsUnique_isometry_of_ne`). The flow `geodesicFlow` on T satisfies `geodesicFlow t (frame g) = frame (g * diagExp t)` (`geodesicFlow_frame`). For every unit tangent vector v there is exactly one isometric embedding c : ℝ → ℍ with initial velocity v, and `geodesicFlow t v` is the velocity vector of c at time t (`existsUnique_isometry`).

**Hyperbolic elements.** A matrix g ∈ SL(2, ℝ) is hyperbolic in the sense of Mathlib exactly when |tr g| > 2 (`isHyperbolic_iff`). Its translation length ℓ is defined as the infimum over z ∈ ℍ of d(z, gz), and its axis as the set of points where the infimum is attained. If g is hyperbolic, then

- ℓ > 0, and g = ±h a_ℓ h⁻¹ for some h ∈ SL(2, ℝ) (`exists_eq_conj_diagExp`);
- |tr g| = 2 cosh(ℓ/2), that is, ℓ = 2 arcosh(|tr g|/2) (`abs_trace_eq_two_mul_cosh`, `translationLength_eq_arcosh`);
- the axis is a geodesic, and g translates it by ℓ (`exists_axis_eq_range_geodesic`);
- |k| ℓ ≤ d(z, gᵏz) for all k ∈ ℤ and z ∈ ℍ, and for k ≠ 0 equality holds exactly on the axis (`abs_mul_translationLength_le`, `dist_zpow_smul_eq_iff`).

Conversely, a matrix in SL(2, ℝ) with positive translation length is hyperbolic (`isHyperbolic_iff_translationLength_pos`). Two hyperbolic matrices are conjugate in SL(2, ℝ) up to sign exactly when they have the same translation length (`translationLength_eq_iff`).

**Common endpoints.** Let Γ be a discrete subgroup of SL(2, ℝ). If two hyperbolic elements of Γ have a common fixed point in ℝ ∪ {∞}, then they have the same axis and the same fixed points in ℝ ∪ {∞} (`axis_eq_of_smul_eq`, `smul_eq_self_iff_of_smul_eq`). The boundary is Mathlib's `OnePoint ℝ` with its action of GL(2, ℝ).

**Periods and orbits.** Let Γ be any subgroup of SL(2, ℝ). For t > 0, the class of a unit tangent vector v in Γ\T returns to itself after time t exactly when t is the translation length of a hyperbolic element of Γ whose axis contains the geodesic of v (`mem_periods_iff`). The same statement without tangent vectors and flows reads as follows: some element of Γ shifts an isometric embedding c : ℝ → ℍ by the time t > 0, that is, satisfies γc(s) = c(s + t) for all s, exactly when the image of c is the axis of a hyperbolic element of Γ with translation length t (`exists_smul_eq_shift_iff`).

We call an orbit closed if it is periodic, that is, if some point of it returns to itself after some time t > 0. This is not the topological notion: on T itself, the quotient by the trivial group, every orbit is a closed subset and none is periodic (`isClosedEmbedding_geodesicFlow`). The flow on Γ\T has a closed orbit in this sense exactly when Γ contains a hyperbolic element (`exists_period_iff_exists_isHyperbolic`).

Now let Γ be discrete. The return times of a point of Γ\SL(2, ℝ), and also of a point of Γ\T, form a closed subgroup of ℝ equal to ℤp for some p ≥ 0 (`exists_periods_frameFlow_eq`, `exists_periods_quotientGeodesicFlow_eq`). If p = 0, the orbit is parametrized injectively by time. If p > 0, time induces a closed embedding of the circle ℝ/ℤp onto the orbit (`frameFlow_injective_or_exists_circle`, `quotientGeodesicFlow_injective_or_exists_circle`). The root theorem `geodesic_injective_or_closed` states this dichotomy on Γ\T for the class of a unit tangent vector v. It identifies p with the least translation length of the hyperbolic elements of Γ whose axis contains the geodesic of v, and shows that the orbit is injective exactly when there are no such elements. In the second case the translation lengths of these elements are p, 2p, 3p, … (`axisLengths_eq_of_isLeast`).

**Stable leaves.** The geodesics of g n_u and g are asymptotic for t → ∞ (`tendsto_dist_geodesic_mul_unipotent`), and for u ≠ 0 they are not asymptotic for t → −∞ (`not_tendsto_dist_geodesic_mul_unipotent_atBot`). The stable leaf of x ∈ Γ\SL(2, ℝ) is the set of all points x a_t n_u. For discrete Γ, the stable leaf of a closed orbit of least period p is the image of an injective continuous map from the cylinder (ℝ/ℤp) × ℝ, and the stable leaves of two different closed orbits are disjoint (`exists_cylinder`, `disjoint_stableLeaf`).

**Modular group.** For the image of SL(2, ℤ), the least positive period of the geodesic flow is 2 arcosh(3/2) = 2 log((3 + √5)/2) (`isLeast_periods_modularGroup`, `arcosh_three_halves`).

## Scope

This is the algebraic and topological model of the geodesic flow. The library constructs no Riemannian metric, connection or Liouville measure, and contains no statement on ergodicity or mixing. Geodesics are isometric embeddings of ℝ for Mathlib's distance on ℍ, not solutions of a differential equation.

`UnitTangent` is a concrete structure. The module [TangentBundle](GeodesicFlowSL2/TangentBundle.lean) compares it with Mathlib's manifold library: it is a closed subspace of `TangentBundle 𝓘(ℂ) ℍ`, with the action given by tangent maps (`UnitTangent.isClosedEmbedding_toTangentBundle`, `UnitTangent.tangentMap_smul`). The condition |v| = im z is imposed by hand, since Mathlib has no hyperbolic metric on this bundle.

The circles above are embedded in Γ\T. Their images in Γ\ℍ can have self-intersections. If Γ contains elliptic elements, Γ\T is the unit tangent bundle of Γ\ℍ only in the sense of orbifolds. The modular group is an example: a closed orbit of the least length 2 arcosh(3/2) passes over the point i, and its image in the quotient of ℍ turns back there, so that the points at the times s and −s, measured from the passage over i, agree (`exists_shortest_orbit_folded`).

An injective orbit is not claimed to be a closed subset or embedded, and stable leaves are not claimed to be embedded, smooth or dense. The results on stable leaves are stated on Γ\SL(2, ℝ) only.

## Modules

- [UnitTangent](GeodesicFlowSL2/UnitTangent.lean): the action on unit tangent vectors, the frame map, PSL(2, ℝ) and the quotients by a subgroup.
- [Geodesic](GeodesicFlowSL2/Geodesic.lean): the diagonal subgroup, geodesics and their derivatives, the geodesic flow, two-point homogeneity, the classification of isometric embeddings of ℝ and the geodesic through two points.
- [TangentBundle](GeodesicFlowSL2/TangentBundle.lean): comparison with Mathlib's tangent bundle and manifold derivative.
- [Hyperbolic](GeodesicFlowSL2/Hyperbolic.lean): normal form, translation length, axis, displacement and conjugacy of hyperbolic elements, and the axis of other elements.
- [CommonEndpoint](GeodesicFlowSL2/CommonEndpoint.lean): fixed points at infinity and the common endpoint lemma.
- [FlowPeriods](GeodesicFlowSL2/FlowPeriods.lean): periods and closed orbits of a continuous flow of ℝ on a Hausdorff space, and flows on orbit spaces.
- [QuotientFlow](GeodesicFlowSL2/QuotientFlow.lean): the two flows on the quotients by Γ, their periods and orbits.
- [StableLeaf](GeodesicFlowSL2/StableLeaf.lean): the horocycle flow and stable leaves of closed orbits.
- [ModularGroup](GeodesicFlowSL2/ModularGroup.lean): the shortest closed orbit for SL(2, ℤ) and its image in the quotient of ℍ.
- [BoundaryCases](GeodesicFlowSL2/BoundaryCases.lean): different periods on the two quotients, and the quotient by SL(2, ℝ).
- [The main module](GeodesicFlowSL2.lean): closed orbits and hyperbolic elements, and the description of all orbits for a discrete group.

## Boundary cases

- **Sign.** The flows on Γ\SL(2, ℝ) and Γ\T can have different periods if −1 ∉ Γ. A return after time t means g a_t g⁻¹ ∈ Γ in the first space (`mem_periods_frameFlow_iff`), and g a_t g⁻¹ ∈ Γ or −g a_t g⁻¹ ∈ Γ in the second one (`mem_periods_quotientGeodesicFlow_iff`). For the group generated by −a₁, the class of the identity matrix has the periods 2ℤ in the first space, and the class of (i, i) has the periods ℤ in the second one (`periods_frameFlow_zpowers_neg_diagExp`, `periods_quotientGeodesicFlow_zpowers_neg_diagExp`).
- **Discreteness in the common endpoint lemma.** The hyperbolic matrices a₁ and a₁n₁ both fix ∞ and have different axes (`axis_diagExp_mul_unipotent_ne`, `exists_isHyperbolic_axis_ne`).
- **Discreteness for the orbits.** For Γ = SL(2, ℝ) the quotient Γ\T is a point, and every time is a period (`periods_quotientGeodesicFlow_top`). The statements on ℤp therefore need a hypothesis on Γ (`not_exists_periods_top_eq_zmultiples`). The relation between periods and hyperbolic elements does not.
- **Other elements.** If g is not hyperbolic, its translation length is 0 and its axis, as defined here, is the set of its fixed points in ℍ (`mem_axis_iff_of_not_isHyperbolic`). It is empty for parabolic g (`axis_eq_empty_of_isParabolic`), one point for elliptic g (`axis_eq_singleton_of_isElliptic`), and all of ℍ for g = ±1 (`axis_one`, `axis_neg`).

## Examples

```lean
import GeodesicFlowSL2

open GeodesicFlowSL2
open scoped MatrixGroups

/-- The axis of a hyperbolic element of a discrete group gives an embedded closed orbit, and the
length of this orbit is at most the translation length of the element. -/
example (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] (γ : SL(2, ℝ)) (hγ : γ ∈ Γ)
    (hh : (γ : GL (Fin 2) ℝ).IsHyperbolic) : ∃ (v : UnitTangent) (p : ℝ), 0 < p ∧
      p ≤ translationLength γ ∧ (∀ s, (geodesicFlow s v).point ∈ axis γ) ∧
        ∃ c : C(AddCircle p, MulAction.orbitRel.Quotient Γ UnitTangent),
          Topology.IsClosedEmbedding c ∧
            ∀ t : ℝ, c t = quotientGeodesicFlow Γ t (Quotient.mk _ v) := by
  obtain ⟨h, hax, -⟩ := exists_axis_eq_range_geodesic hh
  have ha (s : ℝ) : (geodesicFlow s (frame h)).point ∈ axis γ := by
    rw [hax, geodesicFlow_frame_point]
    exact Set.mem_range_self s
  have hl : translationLength γ ∈ axisLengths Γ (frame h) := ⟨γ, hγ, hh, rfl, ha⟩
  rcases geodesic_injective_or_closed Γ (frame h) with ⟨he, -⟩ | ⟨p, hp, hm, c, hc, hct, -⟩
  · rw [he] at hl
    exact hl.elim
  · exact ⟨frame h, p, hp, hm.2 hl, ha, c, hc, hct⟩
```

```lean
import GeodesicFlowSL2

open GeodesicFlowSL2 UpperHalfPlane
open scoped MatrixGroups

/-- Two hyperbolic elements of a discrete group which fix `∞` have the same axis. -/
example (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] (g h : SL(2, ℝ)) (hg : g ∈ Γ) (hh : h ∈ Γ)
    (hg' : (g : GL (Fin 2) ℝ).IsHyperbolic) (hh' : (h : GL (Fin 2) ℝ).IsHyperbolic)
    (hg₀ : g 1 0 = 0) (hh₀ : h 1 0 = 0) : axis g = axis h :=
  axis_eq_of_smul_eq hg hh hg' hh' (OnePoint.smul_infty_eq_self_iff.mpr hg₀)
    (OnePoint.smul_infty_eq_self_iff.mpr hh₀)

/-- The seventh power of a hyperbolic matrix moves every point by at least seven times the
translation length. -/
example (g : SL(2, ℝ)) (hg : (g : GL (Fin 2) ℝ).IsHyperbolic) (z : ℍ) :
    7 * translationLength g ≤ dist z (g ^ (7 : ℤ) • z) := by
  simpa using abs_mul_translationLength_le hg 7 z
```

## Related work

The description of the geodesic flow by right multiplication on PSL(2, ℝ) is classical, see Katok, *Fuchsian Groups*, and Bekka and Mayer, *Ergodic Theory and Topological Dynamics of Group Actions on Homogeneous Spaces*.

A [formalized paper on horocycle flows](https://github.com/google-deepmind/formal-papers-2025/blob/c35046c6f54f42487dcdc813a46d326f771723eb/arxiv/2512.13519/Papers/arxiv_2512_13519/HorocycleFlow.lean#L177) defines the geodesic and horocycle flows on quotients of PSL(2, ℝ) by right multiplication. [TauCeti](https://github.com/TauCetiProject/TauCeti/blob/b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70/TauCeti/Analysis/Complex/Conformal/Poincare/Geodesic.lean) proves that the Poincaré disc is a geodesic space and leaves the uniqueness of geodesics aside, and it studies the [universal cover of SL(2, ℝ)](https://github.com/TauCetiProject/TauCeti/blob/b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70/TauCeti/Geometry/Manifold/Riemannian/SL2Tilde/Projection.lean#L55) as a Riemannian manifold. [PaperLib](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Geometry/Hyperbolic/KleinBall.lean) develops geodesics in the hyperboloid and Klein models in any dimension. The present library concentrates on velocities, translation lengths, periods and closed orbits for an arbitrary discrete group. None of these projects is a dependency.

## Build and verification

Use Git, Python 3.9 or later, and elan with the pinned Lean 4.36.0 toolchain. Mathlib is locked at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` in [lake-manifest.json](lake-manifest.json). Run these commands at the root of a fresh checkout.

```sh
lake exe cache get
python3 scripts/audit.py
lake env python3 scripts/audit.py --negative
```

For ordinary development run `lake build`. The audit builds the project itself. Start with no project directory at `.lake/build/lib/lean`. A populated dependency cache is allowed. The Mathlib cache is optional and building from source may take substantially longer.

[The audit](scripts/audit.py) checks the Lean version and commit, compares the sources, build inputs, audit scripts, README, workflow, license, citation and Git metadata files with [reviewed hashes](scripts/reviewed.json), checks dependency revisions and Git status, and requires all three object parts for each module. The hashes detect changes relative to this revision. Review intentional edits and update the corresponding hashes before repeating the checks.

[Inspection](scripts/Inspect.lean.in) loads the package root at the private level. It compares actual module membership with the [inventory](scripts/declarations.json), rejects local axioms and unsafe or partial constants, then visits dependencies of all local constants, including generated and private ones. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The script also prints explicit types and individual axiom reports for 62 named declarations and compiles the Lean examples above.

The pinned toolchain's `replayFromImports` in `$(lean --print-prefix)/src/lean/LeanChecker.lean` runs in a separate process for each project module. It uses Lean's kernel and trusts the imported environments. The underlying replay skips unsafe and partial constants, hence the separate check. The optional `--fresh` requests a larger replay including imports. It can be expensive and is outside the default checks. Neither replay authenticates the compiler or the dependency cache.

The negative tests distinguish several checks. Removing a name from the pinned list triggers a digest mismatch. Requesting a nonexistent declaration separately exercises membership in the compiled project. Disposable source mutations cover unlisted modules, incomplete proofs, extra axioms, compilation errors, native evaluation, partial definitions and failed subprocesses. The source guard includes comments. Separate compiled controls test the object checker on native evaluation, a partial definition and a nonrecursive unsafe definition without the source guard. The two declaration flags have distinct diagnostics. Additional controls delete a private object part, add a stray object and change the citation and workflow files on disposable copies. The review hash file itself must be checked against the intended Git commit.

## Author, license and citation

This library grew out of earlier Lean proofs and was adapted for independent use with Mathlib. Many proofs were rewritten and further results were added on the way. The novelty of this formalization has not yet been established.

Claude (Anthropic) carried out the extraction, the rewritten and added Lean proofs, the documentation and the local verification. The earlier project was developed with the assistance of other AI agents; its records mention Astra and Gemini-based agents. The contribution of each tool to individual proofs has not been determined. Local verification is described above. Human mathematical review and a hosted CI run require separate confirmation.

Copyright (c) 2026 Dingchuan Zheng. [Apache License 2.0](LICENSE). Dependencies retain their respective licenses.

Please cite Dingchuan Zheng, **GeodesicFlowSL2**, together with the commit and Lean declaration used. See [CITATION.cff](CITATION.cff).
