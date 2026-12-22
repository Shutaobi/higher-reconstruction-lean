import HigherReconstruction.DiagonalBRTVLiteralCokerIteratedConnecting31

/-! Independent reads of the same qAc paths after applying qPerf. These
use only functoriality, not the one-step IsIso input. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory
open FormalDiagonalHessian PointRecovery PointRecovery.Morita
open BoundedCoh
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) (Q : Z2.Factor (P k I) F)

theorem actualLiteralCokerConnectingIterate_zero_image31 [Fintype I]
    (a : Affine F) (initial : Bool) :
    (qPerf31 R).map (actualLiteralCokerConnectingIterate31 s Q a initial 0) =
      (qPerf31 R).map (((qAc R).mapIso
        (actualNativeStalkZeroShiftIso31 (actualLiteralConnectingParityCoker31 s Q initial))).hom) :=
  rfl

theorem actualLiteralCokerConnectingIterate_succ_image31 [Fintype I]
    (a : Affine F) (initial : Bool) (n : ℕ) :
    (qPerf31 R).map (actualLiteralCokerConnectingIterate31 s Q a initial n.succ) =
      (qPerf31 R).map (actualLiteralCokerConnectingIterate31 s Q a initial n) ≫
        (qPerf31 R).map (actualLiteralConnectingParityStep31 s Q a
          (actualLiteralConnectingParityAt31 initial n) (actualLiteralConnectingShiftIndex31 n)) := by
  rw [actualLiteralCokerConnectingIterate_succ31 s Q a initial n, CategoryTheory.Functor.map_comp]

theorem actualLiteralCokerConnectingIterateNat_image31 [Fintype I]
    (a : Affine F) (initial : Bool) (n : ℕ) :
    (qPerf31 R).map (actualLiteralCokerConnectingIterateNat31 s Q a initial n) =
      (qPerf31 R).map (actualLiteralCokerConnectingIterate31 s Q a initial n) ≫
        (qPerf31 R).map (actualLiteralConnectingLevelNatIso31 s Q initial n).hom :=
  CategoryTheory.Functor.map_comp (qPerf31 R) _ _

#print axioms actualLiteralCokerConnectingIterate_zero_image31
#print axioms actualLiteralCokerConnectingIterate_succ_image31
#print axioms actualLiteralCokerConnectingIterateNat_image31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
