import HigherReconstruction.DiagonalBRTVActualEPCokerNativeVerdierCore31
import HigherReconstruction.DiagonalBRTVActualSYLiteralCokerTypedSquares31

/-! The native placement of the literal cokernel reads the actual
ordinary cokernel arrow, not merely the two chosen labels. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita BoundedCoh
universe u
variable (k : Type u) [Field k] {I R : Type u} [Fintype I] [CommRing R] [Algebra k R]
  [IsLocalRing R] {F : P k I} (s : Fibre k R F) (a : Affine F)
variable (hCW : CW93PublishedFiniteStatement31 k R)
set_option maxRecDepth 4300

private abbrev epArrowLiteralTable31 (F : P k I) : Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "ℒ" => epArrowLiteralTable31 k F

def EPActualCokerNativeSecond_closedMap31 {Q T : Z2.Label F} (x : (ℒ).ZMap Q T 0) :
    (EPActualCokerIntoNativeSecond31 k s a hCW).obj ⟨Q⟩ ⟶
      (EPActualCokerIntoNativeSecond31 k s a hCW).obj ⟨T⟩ :=
  (EPActualCokerIntoNativeSecond31 k s a hCW).map
    (show (⟨Q⟩ : Table.OriginalHZeroObj31 (ℒ)) ⟶ ⟨T⟩ from Table.degreeZero x)

theorem EPActualCokerNativeSecond_naturality31 {Q T : Z2.Label F} (x : (ℒ).ZMap Q T 0) :
    actualArrowSquare31 (D:=SecondDerived31 R)
      (EPActualCokerNativeSecond_closedMap31 k s a hCW x)
      (EPActualCokerNativeSecond_objIso31 k s a hCW Q).hom
      (EPActualCokerNativeSecond_objIso31 k s a hCW T).hom
      (typedLiteralNativeCokerMap31 k s x) := by
  let E := actualSYReferenceSecondEquiv31 k s hCW
  let j := actualSYReferenceSecondFunctor_coherentIso31 k (R:=R)
  exact actualArrowSquare_whiskerBack31 E
    (typedLiteralNativeCokerMap31 k s x)
    (typedLiteralSYCokerMap31 k s x)
    (j.inv.app (typedLiteralCokerCoherent31 k s Q))
    (j.inv.app (typedLiteralCokerCoherent31 k s T))
    (typedLiteralSYCoker_invNaturality31 k s a x)

#print axioms EPActualCokerNativeSecond_closedMap31
#print axioms EPActualCokerNativeSecond_naturality31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
