import HigherReconstruction.DiagonalBRTVLiteralShiftedConnectingRoof31

/-! Odd and even are just indices for the two original coherent Cokers.
At every integer r dispatch to the already constructed normalized map,
without making a choice of any other representative or sign. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory
open FormalDiagonalHessian PointRecovery PointRecovery.Morita
open BoundedCoh SYStalk.StalkBounded
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) (Q : Z2.Factor (P k I) F)

def actualLiteralConnectingParityCoker31 : Bool → Coh R
  | false => s.entryCok Q
  | true => s.literalShiftCokCoh31 Q

def actualLiteralConnectingParityStep31 [Fintype I] (a : Affine F) (odd : Bool) (r : ℤ) :
    (qAc R).obj (nativeShift31 (object (actualLiteralConnectingParityCoker31 s Q odd)) r) ⟶
      (qAc R).obj (nativeShift31
        (object (actualLiteralConnectingParityCoker31 s Q (Bool.not odd))) (r+1)) := by
  cases odd
  · exact actualLiteralEvenShiftedConnectingRoof31 s Q a r
  · exact actualLiteralOddShiftedConnectingRoof31 s Q a r

theorem actualLiteralConnectingParityStep_even31 [Fintype I] (a : Affine F) (r : ℤ) :
    actualLiteralConnectingParityStep31 s Q a false r =
      actualLiteralEvenShiftedConnectingRoof31 s Q a r := rfl

theorem actualLiteralConnectingParityStep_odd31 [Fintype I] (a : Affine F) (r : ℤ) :
    actualLiteralConnectingParityStep31 s Q a true r =
      actualLiteralOddShiftedConnectingRoof31 s Q a r := rfl

#print axioms actualLiteralConnectingParityCoker31
#print axioms actualLiteralConnectingParityStep31
#print axioms actualLiteralConnectingParityStep_even31
#print axioms actualLiteralConnectingParityStep_odd31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
