import D5ActualPublishedClosedFibreSameULocalOldSectionUnit
import D5ActualPublishedClosedFibreSameULocalMarkedTopRead

/-! The literal map from sections of the original old U into the
actual fibre kernel preserves the original O unit and projection.
On the structure module the unit is exactly rho under the actual
right-unit and inside structure reads. -/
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
variable (s : Finset (Fin 6)) (hs : s.Nonempty) (D : NativeActualOriginalKarMarkedChoice U)
local notation "Iσ" => (s.image nativeD5SixChartIndex)
local notation "Aσ" => NativeD5OriginalKappaOldWindowRing K Iσ
local notation "Bσ" => NativeD5OriginalKappaFibreWindowRing K c i hi Iσ
local notation "Mσ" => NativeD5OriginalKappaOldWindowUSections K U Iσ
local notation "Wσ" => publishedClosedFibreFiniteOpen K c i hi Iσ
local notation "ρσ" => actualKappaOriginalOldWindowScalar K c i hi Iσ
local notation "ησ" => nativeD5OriginalKappaSameULocalOldSectionUnit K U c i hi pt s hs
local notation "Θσ" => nativeD5OriginalKappaSameULocalModuleSectionEquiv K U c i hi pt s hs
local notation "jσ" => nativeD5OriginalKappaSameULocalMarkedUnit K U c i hi pt s hs D
local notation "pσ" => nativeD5OriginalKappaSameULocalMarkedProjection K U c i hi pt s hs D
local notation "aσ" => nativeD5OriginalKappaWindowStructureInsideEquiv K c i hi Iσ
local notation "eρ" => nativeD5OriginalKappaFibreWindowStructureTensorEquiv K c i hi Iσ
local notation "jρ" => nativeD5OriginalKappaOldUMarkedTensorUnit c i hi D Iσ
local notation "pρ" => nativeD5OriginalKappaOldUMarkedTensorProjection c i hi D Iσ

theorem nativeD5OriginalKappaSameULocalOldSectionUnit_preserves_unit (a : Aσ) :
    ησ (nativeD5OriginalKappaOldUMarkedSectionsUnit D Iσ a) =
      (jσ).val.app (op Wσ) ((aσ).symm ((ρσ).hom a)) := by
  letI : Algebra Aσ Bσ := nativeD5OriginalKappaWindowAlgebra K c i hi Iσ
  let x := nativeD5OriginalKappaOldUMarkedSectionsUnit D Iσ a
  let w := (aσ).symm ((ρσ).hom a)
  let e := eρ
  have hscalar : e ((1 : Bσ) ⊗ₜ[Aσ] a) = (ρσ).hom a :=
    (nativeD5OriginalKappaFibreWindowStructureTensorEquiv_tmul K c i hi Iσ 1 a).trans
      (mul_one ((ρσ).hom a))
  have hscalar' : e.symm ((ρσ).hom a) = (1 : Bσ) ⊗ₜ[Aσ] a :=
    (congrArg e.symm hscalar).symm.trans (e.symm_apply_apply ((1 : Bσ) ⊗ₜ[Aσ] a))
  have hunit : Θσ (ησ x) = (1 : Bσ) ⊗ₜ[Aσ] x :=
    (congrArg Θσ (nativeD5OriginalKappaSameULocalOldSectionUnit_reads K U c i hi pt s hs x)).trans
      ((Θσ).apply_symm_apply ((1 : Bσ) ⊗ₜ[Aσ] x))
  apply (Θσ).injective
  calc
    _ = (1 : Bσ) ⊗ₜ[Aσ] x := hunit
    _ = jρ ((1 : Bσ) ⊗ₜ[Aσ] a) :=
      (nativeD5OriginalKappaOldUMarkedTensorUnit_tmul c i hi D Iσ 1 a).symm
    _ = jρ (e.symm ((ρσ).hom a)) := congrArg jρ hscalar'.symm
    _ = jρ (e.symm (aσ w)) :=
      congrArg (fun z : Bσ => jρ (e.symm z)) ((aσ).apply_symm_apply ((ρσ).hom a)).symm
    _ = _ := (nativeD5OriginalKappaSameULocalMarkedUnit_top K U c i hi pt s hs D w).symm

theorem nativeD5OriginalKappaSameULocalOldSectionUnit_preserves_projection (x : Mσ) :
    aσ ((pσ).val.app (op Wσ) (ησ x)) =
      (ρσ).hom (nativeD5OriginalKappaOldUMarkedSectionsProjection D Iσ x) := by
  letI : Algebra Aσ Bσ := nativeD5OriginalKappaWindowAlgebra K c i hi Iσ
  let z := nativeD5OriginalKappaOldUMarkedSectionsProjection D Iσ x
  have hunit : Θσ (ησ x) = (1 : Bσ) ⊗ₜ[Aσ] x :=
    (congrArg Θσ (nativeD5OriginalKappaSameULocalOldSectionUnit_reads K U c i hi pt s hs x)).trans
      ((Θσ).apply_symm_apply ((1 : Bσ) ⊗ₜ[Aσ] x))
  calc
    _ = eρ (pρ (Θσ (ησ x))) :=
      nativeD5OriginalKappaSameULocalMarkedProjection_top K U c i hi pt s hs D (ησ x)
    _ = eρ (pρ ((1 : Bσ) ⊗ₜ[Aσ] x)) :=
      congrArg (fun w : Bσ ⊗[Aσ] Mσ => eρ (pρ w)) hunit
    _ = eρ ((1 : Bσ) ⊗ₜ[Aσ] z) :=
      congrArg eρ (nativeD5OriginalKappaOldUMarkedTensorProjection_tmul c i hi D Iσ 1 x)
    _ = _ := (nativeD5OriginalKappaFibreWindowStructureTensorEquiv_tmul K c i hi Iσ 1 z).trans
      (mul_one ((ρσ).hom z))

#print axioms nativeD5OriginalKappaSameULocalOldSectionUnit_preserves_unit
#print axioms nativeD5OriginalKappaSameULocalOldSectionUnit_preserves_projection
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
end
