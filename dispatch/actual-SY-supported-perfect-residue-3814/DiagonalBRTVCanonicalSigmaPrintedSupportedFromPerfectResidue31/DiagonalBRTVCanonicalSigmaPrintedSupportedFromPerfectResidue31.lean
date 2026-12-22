import HigherReconstruction.DiagonalBRTVOnPerfectMarkedHullRoute31
import HigherReconstruction.DiagonalBRTVActualSYReferenceKaroubiFibre31
import HigherReconstruction.DiagonalBRTVCanonicalSigmaPrintedLiteralComparisonAtPoint31
import HigherReconstruction.DiagonalBRTVComparisonAtPrintedPointEligible31

/-! The BRTV comparison may be supplied at its stated dg-perfect
level and need only carry the one actual residue object. Use the
actual literal model's eligibility and the checked actual SY
Karoubi transfer. Reference whole-model pretriangulation remains
explicit rather than inferred from an ordinary comparison. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open CategoryTheory FormalDiagonalHessian MvPowerSeries
open PointRecovery PointRecovery.Morita Axis.MatrixBar.FirstJet SYStalk.OmegaCup31
universe u v
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {D : Type v} [Fintype D] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {A : Split k I D} (e : R ≃ₐ[k] Hyp A.potential) (nz : A.potential ≠ 0)
variable (hEquiv : (canonicalSigmaPrintedFunctor31 e nz).IsEquivalence)
set_option maxRecDepth 4700

local notation "Ref" => actualSYReferenceSingularity31 k (R:=R)
local notation "Lit" => canonicalSigmaPrintedLiteralSingularity31 e nz hEquiv

theorem canonicalSigmaPrintedLiteralWholeEligible31 :
    (Lit).model.dg.Pretriangulated ∧ Table.Karoubi.closed (Lit).model.dg := by
  let U := canonicalSigmaPrintedLiteralComparisonAtPoint31 e nz hEquiv
  exact ⟨U.through31.pre.mp (Slice.pre _ _),U.through31.karoubi.mp (Source.splitClosed A)⟩

def canonicalSigmaPrintedSupportedFromPerfectResidue31
    (pre : (Ref).model.dg.Pretriangulated)
    (q : OnPerfect (Ref).model (Lit).model)
    (hκ : q.equiv.carries (q.left.yoneda.obj (Ref).residue)
      (q.right.yoneda.obj (Lit).residue)) : Route (Ref).supported (Lit).supported :=
  q.markedHullRouteOfPerfect31
    ⟨pre,actualSYReference_karoubi_from_fixedCoker31 A e nz hEquiv⟩
    (canonicalSigmaPrintedLiteralWholeEligible31 e nz hEquiv) hκ

#print axioms canonicalSigmaPrintedLiteralWholeEligible31
#print axioms canonicalSigmaPrintedSupportedFromPerfectResidue31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
