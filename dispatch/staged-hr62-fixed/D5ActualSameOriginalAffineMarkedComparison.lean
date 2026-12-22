import D5ActualSameOriginalAffinePullbackUniqueness
import D5ActualRelativePullbackProjectionAffine

/-! The affine comparison between two true pullbacks of one chosen
bundle carries the actual old projector to itself. The two target
projectors are constructed on their true section coordinates by
their respective pullback units, not assumed to exist or agree. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X Y : Scheme.{u}} {g : Y ⟶ X} {U : X.Modules}
variable {V V₁ V₂ : Y.Modules}
variable (W : X.Opens) (j : nativeStructureModule X ⟶ U) (p : U ⟶ nativeStructureModule X)

def actualPullbackOldAffineMark (η : NativeActualRelativeSectionUnit g U V)
    (h : η.IsActualAffineBaseChange W) :
    Module.End (nativeActualPullbackRing g W) (chartSections (g ⁻¹ᵁ W) V) :=
  ((η.pulledUnitInclusion j).val.app (op (g ⁻¹ᵁ W))).hom.comp (η.pulledProjectionOnAffine W h p)

theorem actualPullbackOldAffineMark_reads (η : NativeActualRelativeSectionUnit g U V)
    (h : η.IsActualAffineBaseChange W) (x : chartSections W U) :
    actualPullbackOldAffineMark W j p η h (η.nat.app (op W) x) =
      η.nat.app (op W) (evalLinear W U (p ≫ j) x) := by
  rw [actualPullbackOldAffineMark]
  change (η.pulledUnitInclusion j).val.app (op (g ⁻¹ᵁ W))
      (η.pulledProjectionOnAffine W h p (η.nat.app (op W) x)) =
    η.nat.app (op W) (j.val.app (op W) (p.val.app (op W) x))
  rw [η.pulledProjectionOnAffine_reads W h p x, η.pulledUnitInclusion_reads j W (p.val.app (op W) x)]

theorem actualSameOriginalAffinePullbackIso_retains_projector
    (η₁ : NativeActualRelativeSectionUnit g U V₁) (η₂ : NativeActualRelativeSectionUnit g U V₂)
    (h₁ : η₁.IsActualAffineBaseChange W) (h₂ : η₂.IsActualAffineBaseChange W) :
    (actualSameOriginalAffinePullbackIso W η₁ η₂ h₁ h₂).toLinearMap.comp (actualPullbackOldAffineMark W j p η₁ h₁) =
      (actualPullbackOldAffineMark W j p η₂ h₂).comp (actualSameOriginalAffinePullbackIso W η₁ η₂ h₁ h₂).toLinearMap :=
  actualSameOriginalAffinePullbackIso_intertwines W η₁ η₂ h₁ h₂ (evalLinear W U (p ≫ j))
    (actualPullbackOldAffineMark W j p η₁ h₁) (actualPullbackOldAffineMark W j p η₂ h₂)
    (actualPullbackOldAffineMark_reads W j p η₁ h₁) (actualPullbackOldAffineMark_reads W j p η₂ h₂)

#print axioms actualPullbackOldAffineMark_reads
#print axioms actualSameOriginalAffinePullbackIso_retains_projector
end HigherReconstruction.D5ActualAffine
end
