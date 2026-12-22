import HROriginalKMIndependentOldRawTwoBaseChanges

/-! Choose the categorical pullback of the independently built
published 2×16 raw scheme against the original affine arc.
The comparison with the six-chart model preserves both actual
projections, in particular the original affine contraction. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedIndependentArc
open HROriginalKMIndependentOldRawAtlas HROriginalKMSixArcGlued HROriginalKMSixArcToOld
open HROriginalKMSixArcContraction HROriginalKMPrincipalRingScheme HROriginalKMOriginalWireArcEquation
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

local notation "p" => independentOldRawWireProjection K
local notation "g" => exactSpecMap (wireToAffineArc c i hi)

local instance publishedIndependentArc_hasPullback : HasPullback p g := by
  let h := independentOldRawArc_cartesian K c i hi
  exact ⟨⟨⟨PullbackCone.mk _ _ h.w, h.isLimit⟩⟩⟩

abbrev publishedIndependentArc : Scheme.{u} := pullback p g

def publishedIndependentArcToOld := pullback.fst p g

def publishedIndependentArcContraction := pullback.snd p g

theorem publishedIndependentArc_isPullback :
    IsPullback (publishedIndependentArcToOld K c i hi) (publishedIndependentArcContraction K c i hi) p g :=
  IsPullback.of_hasPullback p g

def nativeToPublishedIndependentArc : originalSixArcGlued K c ≅ publishedIndependentArc K c i hi :=
  (independentOldRawArc_cartesian K c i hi).isoPullback

theorem nativeToPublishedIndependentArc_reads_old :
    (nativeToPublishedIndependentArc K c i hi).hom ≫ publishedIndependentArcToOld K c i hi =
      originalSixArcToOld K c ≫ (nativeToIndependentOldRawIso K).hom :=
  (independentOldRawArc_cartesian K c i hi).isoPullback_hom_fst

theorem nativeToPublishedIndependentArc_reads_contraction :
    (nativeToPublishedIndependentArc K c i hi).hom ≫ publishedIndependentArcContraction K c i hi =
      originalSixArcContraction K c i hi :=
  (independentOldRawArc_cartesian K c i hi).isoPullback_hom_snd

#print axioms publishedIndependentArc_isPullback
#print axioms nativeToPublishedIndependentArc_reads_old
#print axioms nativeToPublishedIndependentArc_reads_contraction
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedIndependentArc
