import HROriginalKMOriginalSecondWireOffAffine
import HROriginalKMSixArcWireCartesian

/-! Literal dy and dz restrictions of the actual pre-completion
original six-chart arc contraction. Both native identity-valued
pullback squares use exactly the original affine section deviations. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSixOffAffine
open HROriginalFirstWire HROriginalSecondSixthGlue HROriginalFirstWireOffAffine HROriginalSecondWireOffAffine
open HROriginalKMSixArcWireCartesian HROriginalKMSixArcGlued HROriginalKMSixArcContraction
open HROriginalKMOriginalWireArcEquation HROriginalKMPrincipalRingScheme HROriginalKMOffIdentityPasting
universe u
variable {K : Type u} [Field K] [CharZero K]
variable (c i : K) (hi : i ^ 2 = -1) (d : Surface c)
variable (hd : d = offSectionDy c ∨ d = offSectionDz c)

theorem originalSixOffAffine_overWire :
    IsPullback (originalSecondOffAffineLift c i hi d hd) (𝟙 _)
      (literalSixChartToFirst K ≫ toOriginalHypersurface K)
      (exactPrincipalSpec d ≫ exactSpecMap (wireToAffineArc c i hi)) :=
  identityPullback_paste_vert (originalFirstOffAffine_isPullback c i hi d hd)
    (originalSecondOffAffine_isPullback c i hi d hd)

def originalSixArcOffAffineLift : originalOffAffineDomain c d ⟶ originalSixArcGlued K c :=
  identityPullback_lift_through (originalSixArc_global_cartesian_over_wire K c i hi)
    (originalSixOffAffine_overWire c i hi d hd)

theorem originalSixArcOffAffine_isPullback :
    IsPullback (originalSixArcOffAffineLift c i hi d hd) (𝟙 _)
      (originalSixArcContraction K c i hi) (exactPrincipalSpec d) :=
  identityPullback_lift_through_isPullback _ _

def originalSixArcOffDyLift := originalSixArcOffAffineLift c i hi (offSectionDy c) (Or.inl rfl)
def originalSixArcOffDzLift := originalSixArcOffAffineLift c i hi (offSectionDz c) (Or.inr rfl)

theorem originalSixArcOffDy_isPullback :
    IsPullback (originalSixArcOffDyLift c i hi) (𝟙 _)
      (originalSixArcContraction K c i hi) (exactPrincipalSpec (offSectionDy c)) :=
  originalSixArcOffAffine_isPullback c i hi (offSectionDy c) (Or.inl rfl)

theorem originalSixArcOffDz_isPullback :
    IsPullback (originalSixArcOffDzLift c i hi) (𝟙 _)
      (originalSixArcContraction K c i hi) (exactPrincipalSpec (offSectionDz c)) :=
  originalSixArcOffAffine_isPullback c i hi (offSectionDz c) (Or.inr rfl)

#print axioms originalSixOffAffine_overWire
#print axioms originalSixArcOffAffine_isPullback
#print axioms originalSixArcOffDy_isPullback
#print axioms originalSixArcOffDz_isPullback
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSixOffAffine
