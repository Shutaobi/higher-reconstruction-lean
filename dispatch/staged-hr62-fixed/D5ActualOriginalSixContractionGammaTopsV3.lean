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

local notation "Γ₀" => nativeD5SixGammaOriginal K
local notation "Γ₁" => nativeD5SixGammaArc K c
local notation "Γ₂" => nativeD5SixGammaCompleted K c i hi
local notation "B₀" => OriginalParameters K
local notation "π₀" => nativeD5OriginalSixContraction K
local notation "π₁" => originalSixArcContraction K c i hi
local notation "π₂" => originalSixCompletedContraction K c i hi
local notation "g₁" => originalSixArcToOld K c
local notation "g₂" => originalSixCompletedToArc K c i hi

theorem nativeD5OriginalSixArcContraction_square :
    g₁ ≫ π₀ = π₁ ≫ Spec.map (CommRingCat.ofHom (wireToAffineArc c i hi)) :=
  (originalSixArcContraction_original_square K c i hi).symm

theorem nativeD5OriginalSixCompletedContraction_square :
    g₂ ≫ π₁ = π₂ ≫ Spec.map (CommRingCat.ofHom (morphism c)) :=
  (originalSixCompletedContraction_original_square K c i hi).symm

theorem nativeD5ActualSixContraction_tops_ofActualGamma
    (old : IsIso (π₀).appTop)
    (first :
      letI : Algebra B₀ (Base K) := originalWireArcDiskAlgebra c
      letI : Algebra B₀ Γ₀ := (originalWireGammaCartan π₀).toAlgebra
      letI : Algebra (Base K) Γ₁ := (originalArcGammaDisk c π₁).toAlgebra
      (Base K ⊗[B₀] Γ₀) ≃ₐ[Base K] Γ₁)
    (firstReads :
      letI : Algebra B₀ (Base K) := originalWireArcDiskAlgebra c
      letI : Algebra B₀ Γ₀ := (originalWireGammaCartan π₀).toAlgebra
      ∀ x : Γ₀, first ((1 : Base K) ⊗ₜ[B₀] x) = (g₁).appTop.hom x)
    (second :
      letI : Algebra (Surface c) (Local.BaseRing c) := completedOriginalTargetAlgebra c
      letI : Algebra (Surface c) Γ₁ := (nativeActualContractionGammaHom π₁).toAlgebra
      letI : Algebra (Local.BaseRing c) Γ₂ := (nativeActualContractionGammaHom π₂).toAlgebra
      (Local.BaseRing c ⊗[Surface c] Γ₁) ≃ₐ[Local.BaseRing c] Γ₂)
    (secondReads :
      letI : Algebra (Surface c) (Local.BaseRing c) := completedOriginalTargetAlgebra c
      letI : Algebra (Surface c) Γ₁ := (nativeActualContractionGammaHom π₁).toAlgebra
      ∀ y : Γ₁, second ((1 : Local.BaseRing c) ⊗ₜ[Surface c] y) = (g₂).appTop.hom y) :
    IsIso (π₁).appTop ∧ IsIso (π₂).appTop := by
  have h₁ : IsIso (π₁).appTop := originalArcContraction_appTop_isIso_ofGammaTensor c i hi π₀ π₁ g₁
    (nativeD5OriginalSixArcContraction_square K c i hi) old first firstReads
  exact ⟨h₁, originalCompletedContraction_appTop_isIso_ofGammaTensor c π₁ π₂ g₂
    (nativeD5OriginalSixCompletedContraction_square K c i hi) h₁ second secondReads⟩

#print axioms nativeD5OriginalSixArcContraction_square
#print axioms nativeD5OriginalSixCompletedContraction_square
#print axioms nativeD5ActualSixContraction_tops_ofActualGamma
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixGammaTops
end
