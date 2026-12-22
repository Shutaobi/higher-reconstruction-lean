import HROriginalKMPublishedActualArcFiveFiniteType
import HROriginalKMPublishedCompletedRawFiveFiniteType
import HigherReconstruction.D5GeoDiskFinite

/-! Noetherianity of the two genuine chart rings in the exact regular
base-change comparison. The first arc is unconditional. For the
completed chart the only displayed input is Noetherianity of the
actual completed base; no regularity is assumed. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalRawFiveGenerators
open HigherReconstruction.D5Contact.Formal.Geometry
open W4Universal UniversalResidual RawProjectiveMixedSwitch
open HROriginalPublishedRawFrameCompletedSpec HROriginalKMRawAllExactPullbacks
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (c i : K) (hi : i ^ 2 = -1)

local instance noethFiveReadWholeRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance noethFiveReadDenseRing : CommRing (OldVDenseU K) :=
  inferInstanceAs (CommRing (Localization.Away (gCoeff K (MvPolynomial.X none))))
local instance noethFiveReadCutRing (a : OriginalPublishedFrameIndex) :
    CommRing (OriginalRawFrameClosureRing K a.1 a.2) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideBaseDense K a.1 a.2))

include i hi in
theorem actualRawArcFiveChart_noetherian (a : OriginalPublishedFrameIndex) :
    IsNoetherianRing (originalArcFiveChartRing K c a) := by
  letI : IsNoetherianRing (HigherReconstruction.D5Contact.Formal.Geometry.Affine.Surface c) :=
    HigherReconstruction.D5Contact.Formal.Geometry.Affine.surface_noetherian c
  letI := originalArcChartAlgebra K c i hi a
  letI : Algebra.FiniteType (HigherReconstruction.D5Contact.Formal.Geometry.Affine.Surface c)
      (originalArcFiveChartRing K c a) := actualOriginalRawArcChart_finiteType K c i hi a
  exact Algebra.FiniteType.isNoetherianRing
    (HigherReconstruction.D5Contact.Formal.Geometry.Affine.Surface c) (originalArcFiveChartRing K c a)

theorem actualRawCompletedFiveChart_noetherian (a : OriginalPublishedFrameIndex)
    (h : IsNoetherianRing (Local.BaseRing c)) :
    IsNoetherianRing (originalCompletedFiveChartRing K c i hi a) := by
  letI : IsNoetherianRing (Local.BaseRing c) := h
  letI := originalCompletedChartAlgebra K c i hi a
  letI : Algebra.FiniteType (Local.BaseRing c) (originalCompletedFiveChartRing K c i hi a) :=
    publishedCompletedRawChart_finiteType K c i hi a
  exact Algebra.FiniteType.isNoetherianRing (Local.BaseRing c) (originalCompletedFiveChartRing K c i hi a)

#print axioms actualRawArcFiveChart_noetherian
#print axioms actualRawCompletedFiveChart_noetherian
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalRawFiveGenerators
