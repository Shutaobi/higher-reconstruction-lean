import D5ActualNativeSixPrincipalPushFromCut
import D5ActualCompletedGlobalEndPushRegularPair

/-! The two genuine inverse affine charts provide the local maps
used by the original regular-pair push theorem. Their scalar read
forces them to lie over the actual contraction, not just isomorphic
rings chosen elsewhere. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMSixCompletedGlued HROriginalKMSixCompletedContraction
universe u

structure NativeActualContractionPrincipalWitness {X : Scheme.{u}} {R : CommRingCat.{u}}
    (π : X ⟶ Spec R) (a : R) where
  j : Spec (CommRingCat.of (Localization.Away a)) ⟶ X
  immersion : IsOpenImmersion j
  range : letI := immersion
    π ⁻¹ᵁ (PrimeSpectrum.basicOpen a) = j.opensRange
  scalar : j ≫ π = Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away a)))

variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

private abbrev nativeD5TwoPrincipalEndAlgebra
    (T : (originalSixCompletedGlued K c i hi).Modules) :
    Algebra (Local.BaseRing c) (End T) :=
  nativeActualGlobalEndBaseAlgebra (nativeActualContractionGammaHom
    (originalSixCompletedContraction K c i hi)) T

private abbrev nativeD5TwoPrincipalSectionModule
    (T : (originalSixCompletedGlued K c i hi).Modules) :
    Module (Local.BaseRing c) (NativeActualGlobalSections T) :=
  nativeActualGlobalSectionBaseModule (nativeActualContractionGammaHom
    (originalSixCompletedContraction K c i hi)) T

theorem nativeD5CompletedEndPush_bijective_of_two_principal_witnesses
    (T : (originalSixCompletedGlued K c i hi).Modules)
    (point : ∀ q, NativeActualTPointwiseSplit T (nativeD5CompletedSixOrderedAtlas K c i hi q))
    (j : nativeStructureModule (originalSixCompletedGlued K c i hi) ⟶ T)
    (p : T ⟶ nativeStructureModule (originalSixCompletedGlued K c i hi))
    (split : j ≫ p = 𝟙 _)
    (y : NativeActualContractionPrincipalWitness (originalSixCompletedContraction K c i hi) (Local.dy c))
    (z : NativeActualContractionPrincipalWitness (originalSixCompletedContraction K c i hi) (Local.dz c))
    (refl : letI := nativeD5TwoPrincipalEndAlgebra K c i hi T
      Module.IsReflexive (Local.BaseRing c) (End T))
    (fp : letI := nativeD5TwoPrincipalSectionModule K c i hi T
      Module.FinitePresentation (Local.BaseRing c) (NativeActualGlobalSections T)) :
    Function.Bijective (nativeActualGlobalEndPush
      (nativeActualContractionGammaHom (originalSixCompletedContraction K c i hi)) T) := by
  letI : IsOpenImmersion y.j := y.immersion
  letI : IsOpenImmersion z.j := z.immersion
  let π := originalSixCompletedContraction K c i hi
  have readY := nativeD5CompletedEndPush_bijective_of_original_principal_cut K c i hi T point
    (Local.dy c) y.j y.range y.scalar fp
  have readZ := nativeD5CompletedEndPush_bijective_of_original_principal_cut K c i hi T point
    (Local.dz c) z.j z.range z.scalar fp
  exact nativeActualCompletedGlobalEndPush_bijective c π j p split refl readY readZ.2

#print axioms nativeD5CompletedEndPush_bijective_of_two_principal_witnesses
end HigherReconstruction.D5ActualAffine
end
