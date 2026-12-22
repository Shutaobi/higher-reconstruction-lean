import HigherReconstruction.DiagonalWalkNativeOrdinaryLowenBChain31
import HigherReconstruction.DiagonalWalkNativeHochArityGaugeLinear31

/-! The original actual complex is identified with the ordinary
Lowen +[b,−] convention by the natural internal parity equivalence. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights DiagonalTower
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,max u v,w} k S}
variable {x y : S} {p n : ℤ}
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 156000

def nativeOrdinaryLowenCochain31 (L : Table.{u,max u v,w} k S) : Cochain.{u,max u v w} k where
  X r := multilinearTerms31 L r
  d r := (nativeHochActualArityGauge31 L (r+1)).toLinearMap.comp
    (((actualWalkHochschild31 L).d r).comp (nativeHochActualArityGauge31 L r).toLinearMap)
  dd r x := by
    let E := nativeHochActualArityGauge31 L (r+1)
    let a := nativeHochActualArityGauge31 L r x
    change nativeHochActualArityGauge31 L ((r+1)+1)
      ((actualWalkHochschild31 L).d (r+1) (E (E ((actualWalkHochschild31 L).d r a))))=0
    rw [nativeHochActualArityGauge_involutive31,(actualWalkHochschild31 L).dd,map_zero]

def nativeOrdinaryLowenChain31 (L : Table.{u,max u v,w} k S) :
    Chain (actualWalkHochschild31 L) (nativeOrdinaryLowenCochain31 L) where
  app r := (nativeHochActualArityGauge31 L r).toLinearMap
  comm r f := by
    let E := nativeHochActualArityGauge31 L r
    change nativeHochActualArityGauge31 L (r+1) ((actualWalkHochschild31 L).d r (E (E f)))=
      nativeHochActualArityGauge31 L (r+1) ((actualWalkHochschild31 L).d r f)
    rw [nativeHochActualArityGauge_involutive31]

theorem nativeOrdinaryLowenCochain_read31 (f : multilinearTerms31 L (p+1))
    (w : Walk L x y) (h : w.deg+((p+1)+1)=n) :
    rawCoeff31 ((nativeOrdinaryLowenCochain31 L).d (p+1) f).val w h =
      commutator (nativeOrdinaryLowenB31 L) (rawCoeff31 f.val) w (by omega) := by
  let a := nativeHochActualArityGauge31 L (p+1) f
  have e : nativeHochActualArityGauge31 L (p+1) a=f := nativeHochActualArityGauge_involutive31 f
  have hE : @Eq (TermsAt L (p+1))
      (@nativeHochArityGauge31 k _ S L (p+1) (rawCoeff31 a.val)) (@rawCoeff31 k _ S L (p+1) f.val) := by
    funext A B j u h'
    exact (nativeHochActualArityGauge_read31 a u h').symm.trans
      (congrArg (fun t : multilinearTerms31 L (p+1) => rawCoeff31 t.val u h') e)
  calc
    _ = nativeHochArityGauge31 (nativeTermsDiff31 (rawCoeff31 a.val)) w h :=
      nativeHochActualArityGauge_read31 (multilinearDiff31 L (p+1) a) w h
    _ = commutator (nativeOrdinaryLowenB31 L) (nativeHochArityGauge31 (rawCoeff31 a.val)) w (by omega) :=
      nativeOrdinaryLowenB_differential31 a.property w h
    _ = _ := by rw [hE]

#print axioms nativeOrdinaryLowenCochain31
#print axioms nativeOrdinaryLowenChain31
#print axioms nativeOrdinaryLowenCochain_read31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
