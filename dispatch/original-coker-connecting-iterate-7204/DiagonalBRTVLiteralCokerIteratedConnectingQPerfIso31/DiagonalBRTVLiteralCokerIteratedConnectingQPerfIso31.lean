import HigherReconstruction.DiagonalBRTVLiteralCokerIteratedConnectingQPerfImages31
import HigherReconstruction.DiagonalBRTVLiteralShiftedConnectingQPerfInversion31

/-! Each literal alternating path has invertible qPerf image. This is
induction on the images of the already normalized qAc connecting maps,
not an action of shift on the second quotient. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory
open FormalDiagonalHessian PointRecovery PointRecovery.Morita
open BoundedCoh SYStalk.StalkBounded
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) (Q : Z2.Factor (P k I) F)

theorem actualLiteralConnectingParityStep_qPerfIsIso31 [Fintype I]
    (a : Affine F) (odd : Bool) (r : ℤ) :
    IsIso ((qPerf31 R).map (actualLiteralConnectingParityStep31 s Q a odd r)) := by
  cases odd
  · exact actualLiteralEvenShiftedConnectingRoof_qPerfIsIso31 s Q a r
  · exact actualLiteralOddShiftedConnectingRoof_qPerfIsIso31 s Q a r

theorem actualLiteralCokerConnectingIterate_qPerfIsIso31 [Fintype I]
    (a : Affine F) (initial : Bool) (n : ℕ) :
    IsIso ((qPerf31 R).map (actualLiteralCokerConnectingIterate31 s Q a initial n)) := by
  induction n with
  | zero =>
      rw [actualLiteralCokerConnectingIterate_zero_image31 s Q a initial]
      infer_instance
  | succ n ih =>
      letI : IsIso ((qPerf31 R).map (actualLiteralCokerConnectingIterate31 s Q a initial n)) := ih
      letI : IsIso ((qPerf31 R).map (actualLiteralConnectingParityStep31 s Q a
          (actualLiteralConnectingParityAt31 initial n) (actualLiteralConnectingShiftIndex31 n))) :=
        actualLiteralConnectingParityStep_qPerfIsIso31 s Q a _ _
      rw [actualLiteralCokerConnectingIterate_succ_image31 s Q a initial n]
      infer_instance

theorem actualLiteralCokerConnectingIterateNat_qPerfIsIso31 [Fintype I]
    (a : Affine F) (initial : Bool) (n : ℕ) :
    IsIso ((qPerf31 R).map (actualLiteralCokerConnectingIterateNat31 s Q a initial n)) := by
  letI : IsIso ((qPerf31 R).map (actualLiteralCokerConnectingIterate31 s Q a initial n)) :=
    actualLiteralCokerConnectingIterate_qPerfIsIso31 s Q a initial n
  rw [actualLiteralCokerConnectingIterateNat_image31 s Q a initial n]
  infer_instance

def actualLiteralCokerConnectingIterateNatQPerfIso31 [Fintype I]
    (a : Affine F) (initial : Bool) (n : ℕ) :
    (qPerf31 R).obj ((qAc R).obj (object (actualLiteralConnectingParityCoker31 s Q initial))) ≅
      (qPerf31 R).obj ((qAc R).obj (nativeShift31
        (object (actualLiteralConnectingCokerAt31 s Q initial n)) (n : ℤ))) := by
  letI := actualLiteralCokerConnectingIterateNat_qPerfIsIso31 s Q a initial n
  exact asIso ((qPerf31 R).map (actualLiteralCokerConnectingIterateNat31 s Q a initial n))

theorem actualLiteralCokerConnectingIterateNatQPerfIso_hom31 [Fintype I]
    (a : Affine F) (initial : Bool) (n : ℕ) :
    (actualLiteralCokerConnectingIterateNatQPerfIso31 s Q a initial n).hom =
      (qPerf31 R).map (actualLiteralCokerConnectingIterateNat31 s Q a initial n) :=
  rfl

#print axioms actualLiteralConnectingParityStep_qPerfIsIso31
#print axioms actualLiteralCokerConnectingIterate_qPerfIsIso31
#print axioms actualLiteralCokerConnectingIterateNat_qPerfIsIso31
#print axioms actualLiteralCokerConnectingIterateNatQPerfIso31
#print axioms actualLiteralCokerConnectingIterateNatQPerfIso_hom31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
