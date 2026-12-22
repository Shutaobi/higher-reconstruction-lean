import HigherReconstruction.DiagonalBRTVCanonicalConstructedProjectiveQuartetInputs31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulConstructedPerfectExactImageCancel31
import HigherReconstruction.DiagonalBRTVSecondDerivedEntryCokMapsOntoFromLiteral31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsConstructedDoubleLiteralDrinfeld31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulLiftHZeroFirstLocalization31
import HigherReconstruction.DiagonalBRTVNativeProjectiveQAcHomOntoStacks0649_31

/-! Construct the 7646 packet on the original normalized presentation.
The perfect-localization and entry-map-onto fields are derived at the
same constructed quotient. The named Drinfeld, Stacks, CW, and actual
native second-quotient MCM object-cover inputs remain explicit. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source
open CategoryTheory FormalDiagonalHessian BoundedCoh KoszulBounded31 PointRecovery.Morita
open Fibre SYStalk.OmegaCup31
universe u v
variable {k I R : Type u} {J : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  [Fintype J] [CommRing R] [IsLocalRing R] [Algebra k R]
variable (A : Split k I J) (e : R ≃ₐ[k] Hyp A.potential)
attribute [local irreducible] Source.presentation
local notation "Fπ" => A.normalized.potential
local notation "Sπ" => Source.presentation A e
local notation "Qπ" => nativeAllKoszulConstructedPerfect31 (Source.presentation A e)

def canonicalConstructedProjectiveQuartetFromNamed31 (nz : A.potential ≠ 0)
    (hNamed : Table.Drinfeld34PublishedLiteralPretriangulated31 k)
    (hLift : NativeBoundedProjectiveLiftStacks0649_31 R)
    (hCW : CW93PublishedFiniteStatement31 k R)
    (hObj : SecondDerivedMCMStalkCover31 R (Fintype.card I - 1)) :
    ConstructedProjectiveQuartetInputs31 (k:=k) (I:=I) (R:=R)
      (F:=Fπ) (Sπ) := by
  let a : Affine (Fπ) := Source.regular_fibre A nz
  have hMap : NativeBoundedProjectiveQAcHomOnto31 R :=
    nativeBoundedProjectiveQAcHomOnto_of_Stacks0649_31 hLift
  have hPerfect : NativeAllKoszulPublishedPerfectOnly31 (Sπ) (Qπ) :=
    nativeAllKoszulConstructedPerfectOnly_of_exactRepresentedImage31 (Sπ)
      (actualKoszulCohsConstructedFirstLiteral31 (Fπ)) a
      (actualKoszulCohsConstructedFirstLiteral_isLocalization31 (Fπ) hNamed)
      (nativeAllKoszulLiftHZeroToFirst_isLocalization31 (Fπ)) hNamed hMap
  have hOn : SecondDerivedEntryCokMapsOnto31 k (Sπ) :=
    secondDerivedEntryCokMapsOnto_of_literalStacks0649_31 k (Sπ) a hLift
  exact canonicalConstructedProjectiveQuartetInputs31 A e nz hNamed hLift hPerfect hCW hObj hOn

#print axioms canonicalConstructedProjectiveQuartetFromNamed31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source
end
