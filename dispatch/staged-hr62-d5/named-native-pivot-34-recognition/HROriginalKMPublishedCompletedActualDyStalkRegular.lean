import HROriginalKMSpecStalkMultiplication
import HROriginalKMPublishedCompletedDyDensity

/-! The completed contraction's actual dy has regular germ everywhere
on the same source. The six affine verifications use the already
proved nonzerodivisor at the actual completed chart, not reducedness
or a named regularity theorem. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedOffDensity
open GenericDoubleRoot Weyl Singular
open HROriginalPublishedIndependentCompleted HROriginalPublishedCompletedSixAtlas
open HROriginalKMSixCompletedContraction HROriginalKMSixCompletedGlueTriple HROriginalKMSixArcPairPrincipal
open HROriginalKMOriginalArcChartCompletedRings
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMSchemeStalkMultiplication
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

def originalPublishedCompletedGlobalDy :
    Γ(publishedIndependentCompleted K c i hi, ⊤) :=
  (publishedIndependentCompletedContraction K c i hi).appTop.hom
    ((Scheme.ΓSpecIso (CommRingCat.of (Local.BaseRing c))).inv.hom (Local.dy c))

theorem originalPublishedCompletedGlobalDy_six_read (a : Option (Fin 5)) :
    (publishedCompletedSixIncl K c i hi a).appTop.hom (originalPublishedCompletedGlobalDy K c i hi) =
      (Scheme.ΓSpecIso (CommRingCat.of
        (secondCompletedArcTensor c (originalSixSurfaceWhole K a) i hi))).inv.hom
        (completedTargetToSecondArcTensor c (originalSixSurfaceWhole K a) i hi (Local.dy c)) :=
  global_affine_scalar_pullback (publishedIndependentCompletedContraction K c i hi)
    (publishedCompletedSixIncl K c i hi a)
    (CommRingCat.ofHom (completedTargetToSecondArcTensor c (originalSixSurfaceWhole K a) i hi))
    (publishedCompletedSixIncl_reads_contraction K c i hi a) (Local.dy c)

theorem originalPublishedCompletedGlobalDy_stalk_regular :
    stalkMulInjective (publishedIndependentCompleted K c i hi) (originalPublishedCompletedGlobalDy K c i hi) := by
  apply stalkMulInjective_of_cover (publishedCompletedSixCover K c i hi)
  intro a
  change stalkMulInjective (completedSixChart K c i hi a)
    ((publishedCompletedSixIncl K c i hi a).appTop.hom (originalPublishedCompletedGlobalDy K c i hi))
  rw [originalPublishedCompletedGlobalDy_six_read]
  exact specStalkMulInjective_of_mulInjective
    (CommRingCat.of (secondCompletedArcTensor c (originalSixSurfaceWhole K a) i hi))
    (completedTargetToSecondArcTensor c (originalSixSurfaceWhole K a) i hi (Local.dy c))
    (originalSixCompletedOffDy_mul_injective c i hi a (originalSixArc_chart_domain K c a))

#print axioms originalPublishedCompletedGlobalDy_six_read
#print axioms originalPublishedCompletedGlobalDy_stalk_regular
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedOffDensity
