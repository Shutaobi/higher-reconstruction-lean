import HigherReconstruction.HR67SameFOriginalReducedClosedFibreGluedProjectiveLine
import HigherReconstruction.HR67SameFFiniteReducedClosedFibreBasicOpen
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-! Choose a principal window in the actual finite affine cover of X
above the same y of the glued reduced fibre. Its reduced image under
the same marked P¹ isomorphism is wholly in the fixed left chart.
The chosen lift of the denominator is through the literal radical
quotient, and the section cut on X uses the original chart embedding. -/

noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
universe u

variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}} [IsLocalRing R]
  (f : X ⟶ Spec R)
  (e : nativeSameFOriginalReducedClosedFibreGlued f ≅ markedP1 (NativeSameFClosedResidueRing R))

local instance originalMarkedWindowChartRing (U : X.Opens) : CommRing (chartRing U) :=
  CommRingCat.commRing (X.presheaf.obj (op U))

theorem nativeSameFVdBOriginalPrincipalWindow_at
    (y : nativeSameFOriginalReducedClosedFibreGlued f)
    (hy : e.hom.base y ∈ Set.range (lineInclude (NativeSameFClosedResidueRing R) false).base) :
    ∃ (a : Fin (nativeSameFFiniteAffineSize X)) (b : nativeSameFFiniteAffineRing X a),
      let j := nativeSameFFiniteAffineOldIncl X a
      letI : IsOpenImmersion j := nativeSameFFiniteAffineOldIncl_open X a
      let W := nativeActualChartBasicOpen j b
      let hW := nativeActualChartBasicOpen_le j b
      let d := Spec.map (CommRingCat.ofHom (nativeSameFReducedClosedFibreFaceRead f
        (nativeSameFFiniteAffineOpen X a) W hW))
      let c := nativeSameFOriginalReducedClosedFibreGluedChartIncl f a
      ∃ w : Spec (CommRingCat.of (NativeSameFReducedClosedFibreChartRing f W)),
        (d ≫ c).base w = y ∧
        Set.range (d ≫ c ≫ e.hom).base ⊆
          Set.range (lineInclude (NativeSameFClosedResidueRing R) false).base := by
  obtain ⟨a, x, hx⟩ := nativeSameFOriginalReducedClosedFibreGluedChart_cover f y
  let j := nativeSameFFiniteAffineOldIncl X a
  letI : IsOpenImmersion j := nativeSameFFiniteAffineOldIncl_open X a
  let U := nativeSameFFiniteAffineOpen X a
  let B := NativeSameFReducedClosedFibreChartRing f U
  let c := nativeSameFOriginalReducedClosedFibreGluedChartIncl f a
  let j₀ := lineInclude (NativeSameFClosedResidueRing R) false
  letI : IsOpenImmersion j₀ := lineInclude_isOpen _ _
  let V : (Spec (CommRingCat.of B)).Opens := (c ≫ e.hom) ⁻¹ᵁ j₀.opensRange
  have hxV : x ∈ V := by
    change (c ≫ e.hom).base x ∈ Set.range j₀.base
    rw [Scheme.comp_base_apply]
    change (e.hom.base ((nativeSameFOriginalReducedClosedFibreGluedChartIncl f a).base x)) ∈ _
    rw [hx]
    exact hy
  obtain ⟨_, ⟨b₀, rfl⟩, hb₀, hsub⟩ :=
    (PrimeSpectrum.isTopologicalBasis_basic_opens (R := B)).isOpen_iff.mp V.isOpen x hxV
  let q := nativeSameFReducedClosedFibreQuotient f U
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  obtain ⟨b', hb'⟩ := hq b₀
  let E := nativeActualChartRingIso j
  let b : nativeSameFFiniteAffineRing X a := E.hom b'
  have hbRead : E.inv b = b' :=
    DFunLike.congr_fun (congrArg (fun m : Γ(X, U) ⟶ Γ(X, U) => m.hom) E.hom_inv_id) b'
  have hden : q (E.inv b) = b₀ := (congrArg (fun v : chartRing U => q v) hbRead).trans hb'
  let W := nativeActualChartBasicOpen j b
  let hW := nativeActualChartBasicOpen_le j b
  let C := NativeSameFReducedClosedFibreChartRing f W
  let dQ : B →+* C := nativeSameFReducedClosedFibreFaceRead f U W hW
  let d := Spec.map (CommRingCat.ofHom dQ)
  letI : Algebra B C := dQ.toAlgebra
  have loc : IsLocalization.Away (q (E.inv b)) C :=
    nativeSameFFiniteReducedClosedFibreBasicOpen_localizes f a b
  letI : IsLocalization.Away b₀ C := hden ▸ loc
  have hRange : Set.range d.base = (PrimeSpectrum.basicOpen b₀ : Set (PrimeSpectrum B)) := by
    change Set.range (PrimeSpectrum.comap dQ) = _
    exact PrimeSpectrum.localization_away_comap_range C b₀
  have hLift : x ∈ Set.range d.base := by
    rw [hRange]
    exact hb₀
  obtain ⟨w, hw⟩ := hLift
  refine ⟨a, b, w, ?_, ?_⟩
  · change (d ≫ c).base w = y
    rw [Scheme.comp_base_apply, hw]
    exact hx
  · change Set.range (d ≫ c ≫ e.hom).base ⊆ Set.range j₀.base
    rintro _ ⟨v, rfl⟩
    have hv : d.base v ∈ (PrimeSpectrum.basicOpen b₀ : Set (PrimeSpectrum B)) := by
      rw [← hRange]
      exact ⟨v, rfl⟩
    have hV : d.base v ∈ V := hsub hv
    rw [Scheme.comp_base_apply]
    exact hV

#print axioms nativeSameFVdBOriginalPrincipalWindow_at
end HigherReconstruction.D5ActualAffine
end
