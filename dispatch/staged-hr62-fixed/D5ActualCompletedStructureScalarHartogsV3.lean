import D5ActualScalarHartogsPowerClearing
import D5ActualStructureScalarCutFromWitness
import D5ActualStructureModuleRankOnePointwise
import D5ActualCompletedDyDzFromExactOriginalContraction
import D5ActualCompletedGammaDyScalarRegular

/-! Connected degree-zero scalar identity for the actual completed D5
contraction. The original dy,dz inverse charts, the true finite atlas
of O, and the explicit regular pair discharge Hartogs, without use of
proper duality, the tilting bundle, or a presumed Stein factor. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMSixCompletedContraction HROriginalKMSixCompletedGlued
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

theorem nativeD5CompletedScalarGamma_bijective :
    Function.Bijective (nativeActualContractionGammaHom (originalSixCompletedContraction K c i hi)) := by
  let X := originalSixCompletedGlued K c i hi
  let O := nativeStructureModule X
  let π := originalSixCompletedContraction K c i hi
  let R := CommRingCat.of (Local.BaseRing c)
  let A : CommRingCat.{u} := X.presheaf.obj (op (⊤ : X.Opens))
  let φ : R →+* A := nativeActualContractionGammaHom π
  let U (a : R) := π ⁻¹ᵁ (PrimeSpectrum.basicOpen a)
  have sectionLoc (a : R) : nativeActualStructureCutSectionsLocalization π (U a) a :=
    nativeD5CompletedTopSectionRestrict_localizes K c i hi O
      (fun q => nativeActualStructureModule_pointwiseSplit (nativeD5CompletedSixOrderedAtlas K c i hi q)) a
  let wY := Classical.choice (nativeD5Completed_actual_dy_principalWitness K c i hi)
  let wZ := Classical.choice (nativeD5Completed_actual_dz_principalWitness K c i hi)
  have Y := nativeActualStructureCutRingLocalization_of_witness π (Local.dy c) wY
  have Z := nativeActualStructureCutRingLocalization_of_witness π (Local.dz c) wZ
  have inj : Function.Injective φ :=
    nativeActualContractionGamma_injective_of_scalarCut π (U (Local.dy c)) (Local.dy c)
      Y (Local.pair c).power_cancel
  exact RegularPair.scalarRingHom_bijective_of_powerClearing (R := Local.BaseRing c) (A := A)
    (Local.pair c) φ inj
    (nativeD5CompletedGammaDy_mul_injective K c i hi)
    (nativeActualContractionGamma_clear_of_scalarCut π (U (Local.dy c)) (Local.dy c) Y (sectionLoc (Local.dy c)))
    (nativeActualContractionGamma_clear_of_scalarCut π (U (Local.dz c)) (Local.dz c) Z (sectionLoc (Local.dz c)))

def nativeD5CompletedScalarGamma_ringEquiv :
    Local.BaseRing c ≃+* (originalSixCompletedGlued K c i hi).presheaf.obj
      (op (⊤ : (originalSixCompletedGlued K c i hi).Opens)) :=
  RingEquiv.ofBijective (nativeActualContractionGammaHom (originalSixCompletedContraction K c i hi))
    (nativeD5CompletedScalarGamma_bijective K c i hi)

theorem nativeD5CompletedScalarGamma_ringEquiv_reads (r : Local.BaseRing c) :
    nativeD5CompletedScalarGamma_ringEquiv K c i hi r =
      nativeActualContractionGammaHom (originalSixCompletedContraction K c i hi) r := rfl

#print axioms nativeD5CompletedScalarGamma_bijective
#print axioms nativeD5CompletedScalarGamma_ringEquiv_reads
end HigherReconstruction.D5ActualAffine
end
