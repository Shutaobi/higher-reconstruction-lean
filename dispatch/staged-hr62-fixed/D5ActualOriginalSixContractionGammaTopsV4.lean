import HROriginalKMSixCompletedContraction
import D5ActualOriginalArcGammaTarget
import D5ActualOriginalCompletedGammaTarget

/-! The literal original, arc, and completed contraction tops. Once
Γ comparison for the same chosen T has supplied its two actual
reads, the original affine contraction's top isomorphism propagates
to these exact two geometric maps, not to abstract substitutes. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixGammaTops
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5ActualAffine
open GenericDoubleRoot Weyl Singular HROriginalSecondSixthGlue HROriginalFirstWire
open HROriginalKMSixArcGlued HROriginalKMSixArcContraction HROriginalKMSixArcToOld
open HROriginalKMSixCompletedGlued HROriginalKMSixCompletedContraction HROriginalKMSixCompletedToArc
open HROriginalKMOriginalArcChartCompletedRings HROriginalKMOriginalWireArcEquation
open HROriginalKMOriginalCartanBase HROriginalKMArcGammaTarget HROriginalKMCompletedGammaTarget
open scoped TensorProduct
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (c i : K) (hi : i ^ 2 = -1)

abbrev nativeD5OriginalSixContraction :=
  literalSixChartToFirst K ≫ toOriginalHypersurface K

private abbrev nativeD5SixGammaOriginal : CommRingCat.{u} :=
  (literalSixChartScheme K).presheaf.obj (op (⊤ : (literalSixChartScheme K).Opens))

private abbrev nativeD5SixGammaArc : CommRingCat.{u} :=
  (originalSixArcGlued K c).presheaf.obj (op (⊤ : (originalSixArcGlued K c).Opens))

private abbrev nativeD5SixGammaCompleted : CommRingCat.{u} :=
  (originalSixCompletedGlued K c i hi).presheaf.obj (op (⊤ : (originalSixCompletedGlued K c i hi).Opens))


theorem nativeD5OriginalSixArcContraction_square :
    (originalSixArcToOld K c) ≫ (nativeD5OriginalSixContraction K) = (originalSixArcContraction K c i hi) ≫ Spec.map (CommRingCat.ofHom (wireToAffineArc c i hi)) :=
  (originalSixArcContraction_original_square K c i hi).symm

theorem nativeD5OriginalSixCompletedContraction_square :
    (originalSixCompletedToArc K c i hi) ≫ (originalSixArcContraction K c i hi) = (originalSixCompletedContraction K c i hi) ≫ Spec.map (CommRingCat.ofHom (morphism c)) :=
  (originalSixCompletedContraction_original_square K c i hi).symm

theorem nativeD5ActualSixContraction_tops_ofActualGamma
    (old : IsIso (nativeD5OriginalSixContraction K).appTop)
    (first :
      letI : Algebra (OriginalParameters K) (Base K) := originalWireArcDiskAlgebra c
      letI : Algebra (OriginalParameters K) (nativeD5SixGammaOriginal K) := (originalWireGammaCartan (nativeD5OriginalSixContraction K)).toAlgebra
      letI : Algebra (Base K) (nativeD5SixGammaArc K c) := (originalArcGammaDisk c (originalSixArcContraction K c i hi)).toAlgebra
      (Base K ⊗[(OriginalParameters K)] (nativeD5SixGammaOriginal K)) ≃ₐ[Base K] (nativeD5SixGammaArc K c))
    (firstReads :
      letI : Algebra (OriginalParameters K) (Base K) := originalWireArcDiskAlgebra c
      letI : Algebra (OriginalParameters K) (nativeD5SixGammaOriginal K) := (originalWireGammaCartan (nativeD5OriginalSixContraction K)).toAlgebra
      ∀ x : (nativeD5SixGammaOriginal K), first ((1 : Base K) ⊗ₜ[(OriginalParameters K)] x) = (originalSixArcToOld K c).appTop.hom x)
    (second :
      letI : Algebra (Surface c) (Local.BaseRing c) := completedOriginalTargetAlgebra c
      letI : Algebra (Surface c) (nativeD5SixGammaArc K c) := (nativeActualContractionGammaHom (originalSixArcContraction K c i hi)).toAlgebra
      letI : Algebra (Local.BaseRing c) (nativeD5SixGammaCompleted K c i hi) := (nativeActualContractionGammaHom (originalSixCompletedContraction K c i hi)).toAlgebra
      (Local.BaseRing c ⊗[Surface c] (nativeD5SixGammaArc K c)) ≃ₐ[Local.BaseRing c] (nativeD5SixGammaCompleted K c i hi))
    (secondReads :
      letI : Algebra (Surface c) (Local.BaseRing c) := completedOriginalTargetAlgebra c
      letI : Algebra (Surface c) (nativeD5SixGammaArc K c) := (nativeActualContractionGammaHom (originalSixArcContraction K c i hi)).toAlgebra
      ∀ y : (nativeD5SixGammaArc K c), second ((1 : Local.BaseRing c) ⊗ₜ[Surface c] y) = (originalSixCompletedToArc K c i hi).appTop.hom y) :
    IsIso (originalSixArcContraction K c i hi).appTop ∧ IsIso (originalSixCompletedContraction K c i hi).appTop := by
  have h₁ : IsIso (originalSixArcContraction K c i hi).appTop := originalArcContraction_appTop_isIso_ofGammaTensor c i hi (nativeD5OriginalSixContraction K) (originalSixArcContraction K c i hi) (originalSixArcToOld K c)
    (nativeD5OriginalSixArcContraction_square K c i hi) old first firstReads
  exact ⟨h₁, originalCompletedContraction_appTop_isIso_ofGammaTensor c (originalSixArcContraction K c i hi) (originalSixCompletedContraction K c i hi) (originalSixCompletedToArc K c i hi)
    (nativeD5OriginalSixCompletedContraction_square K c i hi) h₁ second secondReads⟩

#print axioms nativeD5OriginalSixArcContraction_square
#print axioms nativeD5OriginalSixCompletedContraction_square
#print axioms nativeD5ActualSixContraction_tops_ofActualGamma
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixGammaTops
end
