import HigherReconstruction.DiagonalBRTVFullOnFromNormalizedComparisons31
import HigherReconstruction.DiagonalBRTVCanonicalSigmaPrintedLiteralComparison31
import HigherReconstruction.DiagonalSelectedTwOriginal

/-! Original stable rings imply a whole OnPerfect on precisely the
two canonical literal Σ models of the original printed equations.
The stabilizing ring transport persists through both actual equation
rebases before the normalized comparison. The named geometry and
Knörrer at the common stabilized ring are unchanged. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Split
open MvPowerSeries FormalDiagonalHessian
open CategoryTheory PointRecovery.Morita HHPrimitive BRTV BRTV.Source.Raw BRTV.Hyperbolic
open ResidueDual.Node.Chart (Equation Morse)
open scoped Classical
variable {k I I' R R' : Type} [Field k] [CharZero k]
  [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
  [CommRing R] [CommRing R'] [_root_.Algebra k R] [_root_.Algebra k R']
  [IsLocalRing R] [IsLocalRing R']
variable (E : Equation k I R) (F : Equation k I' R') (M : Morse k)
variable (hE : (canonicalSigmaPrintedFunctor31 (E.chart M) (E.split_nz M)).IsEquivalence)
variable (hF : (canonicalSigmaPrintedFunctor31 (F.chart M) (F.split_nz M)).IsEquivalence)
set_option maxRecDepth 6500

local notation "S" => canonicalSigmaPrintedLiteralSingularity31 (E.chart M) (E.split_nz M) hE
local notation "T" => canonicalSigmaPrintedLiteralSingularity31 (F.chart M) (F.split_nz M) hF

theorem canonicalSigma_original_whole_from_stable31
    (roots : Block.RootCondition k) (geoBase : GeometricAt k) (kn : Periodicity k)
    (s : E.StableIsomorphism F) :
    Nonempty (OnPerfect (T).model (S).model) := by
  obtain ⟨m,n,⟨w⟩⟩ := s
  obtain ⟨x⟩ := (E.contact_iterated_chart M m).quotient
  obtain ⟨y⟩ := (F.contact_iterated_chart M n).quotient
  exact full_on_from_normalized_comparisons31 (E.split M) (F.split M)
    (canonicalSigmaPrintedLiteralComparison31 (E.chart M) (E.split_nz M) hE)
    (canonicalSigmaPrintedLiteralComparison31 (F.chart M) (F.split_nz M) hF)
    (E.split_nz M) (F.split_nz M) roots geoBase kn ((x.symm.trans w).trans y)

#print axioms canonicalSigma_original_whole_from_stable31
end HigherReconstruction.Characteristic.K.HExt.Polar.Split
end
