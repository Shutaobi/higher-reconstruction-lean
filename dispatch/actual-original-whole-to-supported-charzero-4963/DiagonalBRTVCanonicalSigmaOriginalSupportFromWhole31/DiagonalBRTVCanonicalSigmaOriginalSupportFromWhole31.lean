import HigherReconstruction.DiagonalBRTVSupportFromFullChartComparisons31
import HigherReconstruction.DiagonalBRTVCanonicalSigmaPrintedLiteralComparison31
import HigherReconstruction.DiagonalSelectedTwOriginal

/-! Whole-to-supported for the same original equations and their same
literal normalized Σ enhancements. Actual finite-End geometry remains
an input on each of those models, not on an unrelated category. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Split
open MvPowerSeries FormalDiagonalHessian
open CategoryTheory PointRecovery.Morita BRTV BRTV.Source.Raw
open ResidueDual.Node.Chart (Equation Morse)
open scoped Classical
variable {k I I' R R' : Type} [Field k] [CharZero k]
  [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
  [CommRing R] [CommRing R'] [_root_.Algebra k R] [_root_.Algebra k R']
  [IsLocalRing R] [IsLocalRing R']
variable (E : Equation k I R) (F : Equation k I' R') (M : Morse k)
variable (hE : (canonicalSigmaPrintedFunctor31 (E.chart M) (E.split_nz M)).IsEquivalence)
variable (hF : (canonicalSigmaPrintedFunctor31 (F.chart M) (F.split_nz M)).IsEquivalence)
set_option maxRecDepth 6000

local notation "S" => canonicalSigmaPrintedLiteralSingularity31 (E.chart M) (E.split_nz M) hE
local notation "T" => canonicalSigmaPrintedLiteralSingularity31 (F.chart M) (F.split_nz M) hF

theorem canonicalSigma_original_support_from_whole31
    (s : SupportModel S) (t : SupportModel T) (p : OnPerfect (T).model (S).model) :
    Nonempty (OnPerfect (T).supported (S).supported) :=
  support_from_full_from_comparisons31 (E.split M) (F.split M)
    (canonicalSigmaPrintedLiteralComparison31 (E.chart M) (E.split_nz M) hE)
    (canonicalSigmaPrintedLiteralComparison31 (F.chart M) (F.split_nz M) hF)
    (E.split_nz M) (F.split_nz M) s t p

#print axioms canonicalSigma_original_support_from_whole31
end HigherReconstruction.Characteristic.K.HExt.Polar.Split
end
