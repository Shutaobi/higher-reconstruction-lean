import HigherReconstruction.DiagonalWalkNativeHochArityGaugeInTensor31
import HigherReconstruction.DiagonalWalkNativeOrdinaryLowenCochain31

/-! The same tensor carrier, with the explicit parity conjugate of the
original differential.  The conjugacy is a chain map and agrees with
the cochain-level standard suspension on the actual coordinates. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalTower
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,max u v,w} k S}
variable {r : ℤ}
set_option maxHeartbeats 1440000
set_option synthInstance.maxHeartbeats 151000

def nativeOrdinaryLowenTensorCochain31 (L : Table.{u,max u v,w} k S) : Cochain.{u,max u v w} k where
  X r := NativeHochTensorCochains31 L r
  d r := (nativeHochTensorArityGauge31 L (r+1)).toLinearMap.comp
    (((nativeHochActualTensorCochain31 L).d r).comp (nativeHochTensorArityGauge31 L r).toLinearMap)
  dd r x := by
    let G := nativeHochTensorArityGauge31 L (r+1)
    let a := nativeHochTensorArityGauge31 L r x
    change nativeHochTensorArityGauge31 L ((r+1)+1)
      ((nativeHochActualTensorCochain31 L).d (r+1) (G (G ((nativeHochActualTensorCochain31 L).d r a))))=0
    rw [nativeHochTensorArityGauge_involutive31,(nativeHochActualTensorCochain31 L).dd,map_zero]

def nativeOrdinaryLowenTensorChain31 (L : Table.{u,max u v,w} k S) :
    Chain (nativeHochActualTensorCochain31 L) (nativeOrdinaryLowenTensorCochain31 L) where
  app r := (nativeHochTensorArityGauge31 L r).toLinearMap
  comm r f := by
    let G := nativeHochTensorArityGauge31 L r
    change nativeHochTensorArityGauge31 L (r+1) ((nativeHochActualTensorCochain31 L).d r (G (G f))) =
      nativeHochTensorArityGauge31 L (r+1) ((nativeHochActualTensorCochain31 L).d r f)
    rw [nativeHochTensorArityGauge_involutive31]

theorem nativeOrdinaryLowenTensorCochain_comm31 (f : multilinearTerms31 L r) :
    (nativeOrdinaryLowenTensorCochain31 L).d r (nativeHochActualTensorLinear31 L r f) =
      nativeHochActualTensorLinear31 L (r+1) ((nativeOrdinaryLowenCochain31 L).d r f) := by
  change nativeHochTensorArityGauge31 L (r+1)
    ((nativeHochActualTensorCochain31 L).d r
      (nativeHochTensorArityGauge31 L r (nativeHochActualTensorLinear31 L r f))) =
    nativeHochActualTensorLinear31 L (r+1)
      (nativeHochActualArityGauge31 L (r+1)
        ((actualWalkHochschild31 L).d r (nativeHochActualArityGauge31 L r f)))
  simp only [nativeHochTensorArityGauge_actual31,nativeHochActualTensor_comm31]

#print axioms nativeOrdinaryLowenTensorCochain31
#print axioms nativeOrdinaryLowenTensorChain31
#print axioms nativeOrdinaryLowenTensorCochain_comm31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
