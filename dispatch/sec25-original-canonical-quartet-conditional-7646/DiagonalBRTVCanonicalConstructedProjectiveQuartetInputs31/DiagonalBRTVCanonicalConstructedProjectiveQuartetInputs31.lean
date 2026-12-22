import HigherReconstruction.DiagonalBRTVConstructedProjectiveQuartetInputs31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulConstructedPerfect31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulPublishedPerfectOnly31
import HigherReconstruction.DiagonalBRTVNonzeroNormalizedEquationCardPred31

/-! Supply the actual common quotient, its already proved acyclic
inversion, and the dimension-index arithmetic to the existing 5506
packet on the unchanged normalized presentation. The same-quotient
perfect localization and the exact named CW/Buchweitz input remain
explicit. No comparison with an arbitrary old presentation is used. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source
open CategoryTheory FormalDiagonalHessian BoundedCoh KoszulBounded31 PointRecovery.Morita
open Fibre SYStalk.OmegaCup31
universe u v
variable {k I R : Type u} {J : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  [Fintype J] [CommRing R] [IsLocalRing R] [Algebra k R]
variable (A : Split k I J) (e : R ≃ₐ[k] Hyp A.potential)
attribute [local irreducible] Source.presentation
local notation "Sπ" => Source.presentation A e
local notation "Qπ" => nativeAllKoszulConstructedPerfect31 (Source.presentation A e)

def canonicalConstructedProjectiveQuartetInputs31 (nz : A.potential ≠ 0)
    (hNamed : Table.Drinfeld34PublishedLiteralPretriangulated31 k)
    (hLift : NativeBoundedProjectiveLiftStacks0649_31 R)
    (hPerfect : NativeAllKoszulPublishedPerfectOnly31 (Sπ) (Qπ))
    (hCW : CW93PublishedFiniteStatement31 k R)
    (hMCM : SecondDerivedMCMStalkCover31 R (Fintype.card I - 1))
    (hOn : SecondDerivedEntryCokMapsOnto31 k (Sπ)) :
    ConstructedProjectiveQuartetInputs31 (k:=k) (I:=I) (R:=R)
      (F:=A.normalized.potential) (Sπ) where
  Q := Qπ
  drinfeld := hNamed
  lifting := hLift
  allPerfect := nativeAllKoszulPublishedVerdier_of_perfect31 (Sπ) (Qπ) hPerfect
  cw := hCW
  d := Fintype.card I - 1
  cardEq := Source.normalizedEquationCardPred31 A nz
  cover := hMCM
  onto := hOn

#print axioms canonicalConstructedProjectiveQuartetInputs31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source
end
