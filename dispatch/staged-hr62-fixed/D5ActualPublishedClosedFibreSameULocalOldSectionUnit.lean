import D5ActualPublishedClosedFibreSameULocalModuleSectionEquiv
import Mathlib.RingTheory.IsTensorProduct

/-! The actual source of the kernel's affine section comparison is
the original old U. Its section unit is the original rho extension
of z to 1⊗z, followed by the inverse checked native comparison. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
open AlgebraicGeometry CategoryTheory Opposite
open GenericDoubleRoot Weyl Singular HROriginalKMIndependentOldRawAtlas
open HigherReconstruction.D5ActualAffine
open scoped TensorProduct
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (U : (independentOldRawScheme K).Modules) (c i : K) (hi : i ^ 2 = -1)
variable (pt : NativeActualTPointwiseSplit U (⊤ : (independentOldRawScheme K).Opens))
variable (s : Finset (Fin 6)) (hs : s.Nonempty)
local notation "Iσ" => (s.image nativeD5SixChartIndex)
local notation "Aσ" => NativeD5OriginalKappaOldWindowRing K Iσ
local notation "Bσ" => NativeD5OriginalKappaFibreWindowRing K c i hi Iσ
local notation "Mσ" => NativeD5OriginalKappaOldWindowUSections K U Iσ
local notation "Wσ" => publishedClosedFibreFiniteOpen K c i hi Iσ
local notation "Lσ" => nativeD5OriginalKappaSameULocalModule K U c i hi pt s hs
local notation "ρσ" => actualKappaOriginalOldWindowScalar K c i hi Iσ
local notation "Nσ" => chartSections Wσ Lσ
local notation "Θσ" => nativeD5OriginalKappaSameULocalModuleSectionEquiv K U c i hi pt s hs

def nativeD5OriginalKappaSameULocalOldSectionUnit :
    letI : Module Aσ Nσ := Module.compHom Nσ (ρσ).hom
    Mσ →ₗ[Aσ] Nσ := by
  letI : Algebra Aσ Bσ := nativeD5OriginalKappaWindowAlgebra K c i hi Iσ
  letI : Module Aσ Nσ := Module.compHom Nσ (ρσ).hom
  letI : IsScalarTower Aσ Bσ Nσ := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let e := (Θσ).symm
  exact (e.toLinearMap.restrictScalars Aσ).comp (TensorProduct.mk Aσ Bσ Mσ 1)

theorem nativeD5OriginalKappaSameULocalOldSectionUnit_reads (z : Mσ) :
    letI : Algebra Aσ Bσ := nativeD5OriginalKappaWindowAlgebra K c i hi Iσ
    nativeD5OriginalKappaSameULocalOldSectionUnit K U c i hi pt s hs z =
      (Θσ).symm ((1 : Bσ) ⊗ₜ[Aσ] z) := rfl

theorem nativeD5OriginalKappaSameULocalOldSectionUnit_isBaseChange :
    letI : Algebra Aσ Bσ := nativeD5OriginalKappaWindowAlgebra K c i hi Iσ
    letI : Module Aσ Nσ := Module.compHom Nσ (ρσ).hom
    letI : IsScalarTower Aσ Bσ Nσ := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
    IsBaseChange Bσ (nativeD5OriginalKappaSameULocalOldSectionUnit K U c i hi pt s hs) := by
  letI : Algebra Aσ Bσ := nativeD5OriginalKappaWindowAlgebra K c i hi Iσ
  letI : Module Aσ Nσ := Module.compHom Nσ (ρσ).hom
  letI : IsScalarTower Aσ Bσ Nσ := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  exact IsBaseChange.of_equiv (Θσ).symm
    (fun z => (nativeD5OriginalKappaSameULocalOldSectionUnit_reads K U c i hi pt s hs z).symm)

#print axioms nativeD5OriginalKappaSameULocalOldSectionUnit
#print axioms nativeD5OriginalKappaSameULocalOldSectionUnit_reads
#print axioms nativeD5OriginalKappaSameULocalOldSectionUnit_isBaseChange
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
end
