import HigherReconstruction.DiagonalBRTVConstructedProjectiveQuartetInputs31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulConstructedPerfect31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulPublishedPerfectOnly31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulConstructedPerfectExactImageCancel31
import HigherReconstruction.DiagonalBRTVSecondDerivedEntryCokMapsOntoFromLiteral31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsConstructedDoubleLiteralDrinfeld31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulLiftHZeroFirstLocalization31
import HigherReconstruction.DiagonalBRTVNativeProjectiveQAcHomOntoStacks0649_31
import HigherReconstruction.DiagonalBRTVNativeMCMStalkCoverOfStacks090R31

/-! The constructed quartet on the prescribed literal fibre, independent
of a splitting or a normalizer. Its quotient, native object cover,
and entry maps are all for this very same fibre. The four published
inputs stay explicit. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh KoszulBounded31 PointRecovery.Morita
open SYStalk.OmegaCup31
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [IsLocalRing R] [Algebra k R]
variable {F : P k I}

def constructedProjectiveQuartetInputsOfStacks090R31 (s : Fibre k R F)
    (a : Affine F) (d : ℕ) (hcard : Fintype.card I = d+1)
    (hNamed : Table.Drinfeld34PublishedLiteralPretriangulated31 k)
    (hLift : NativeBoundedProjectiveLiftStacks0649_31 R)
    (hCW : CW93PublishedFiniteStatement31 k R)
    (hStacks : NativeDepthSingletonExtendStacks090R31 (P k I)) :
    ConstructedProjectiveQuartetInputs31 s := by
  let Q := nativeAllKoszulConstructedPerfect31 s
  have hMap : NativeBoundedProjectiveQAcHomOnto31 R :=
    nativeBoundedProjectiveQAcHomOnto_of_Stacks0649_31 hLift
  have hPerfect : NativeAllKoszulPublishedPerfectOnly31 s Q :=
    nativeAllKoszulConstructedPerfectOnly_of_exactRepresentedImage31 s
      (actualKoszulCohsConstructedFirstLiteral31 F) a
      (actualKoszulCohsConstructedFirstLiteral_isLocalization31 F hNamed)
      (nativeAllKoszulLiftHZeroToFirst_isLocalization31 F) hNamed hMap
  have hObj : SecondDerivedMCMStalkCover31 R d :=
    actualNativeSecondDerivedMCMStalkCover_of_Stacks090R31 s a d hcard hStacks
  have hOn : SecondDerivedEntryCokMapsOnto31 k s :=
    secondDerivedEntryCokMapsOnto_of_literalStacks0649_31 k s a hLift
  exact
    { Q := Q
      drinfeld := hNamed
      lifting := hLift
      allPerfect := nativeAllKoszulPublishedVerdier_of_perfect31 s Q hPerfect
      cw := hCW
      d := d
      cardEq := hcard
      cover := hObj
      onto := hOn }

#print axioms constructedProjectiveQuartetInputsOfStacks090R31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
