import HigherReconstruction.DiagonalWalkNativeHochArityGaugeLinear31
import HigherReconstruction.DiagonalWalkActualTensorCochain31

/-! Internal degree parity on precisely the full ordinary tensor
coordinates already identified with the original cochain carrier.
The arity is the literal shape length, not an independently chosen
grading or a truncation. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights DiagonalTower
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,max u v,w} k S}
variable {x y : S} {r : ℤ}
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 152000

theorem nativeHochWalkLength_fill31 (s : NativeHochShape31 S x y) (a : nativeHochTuple31 L s) :
    nativeHochWalkLength31 (nativeHochFill31 L s a)=nativeHochLength31 s := by
  induction s with
  | nil => rfl
  | cons p s ih => exact congrArg (·+1) (ih a.2)

def nativeHochTensorArityGauge31 (L : Table.{u,max u v,w} k S) (r : ℤ) :
    NativeHochTensorCochains31 L r ≃ₗ[k] NativeHochTensorCochains31 L r :=
  let E := nativeHochActualTensorLinear31 L r
  E.symm.trans ((nativeHochActualArityGauge31 L r).trans E)

theorem nativeHochTensorArityGauge_actual31 (f : multilinearTerms31 L r) :
    nativeHochTensorArityGauge31 L r (nativeHochActualTensorLinear31 L r f) =
      nativeHochActualTensorLinear31 L r (nativeHochActualArityGauge31 L r f) := by
  let E := nativeHochActualTensorLinear31 L r
  change E (nativeHochActualArityGauge31 L r (E.symm (E f))) =
    E (nativeHochActualArityGauge31 L r f)
  rw [E.symm_apply_apply]

theorem nativeHochTensorArityGauge_involutive31 (R : NativeHochTensorCochains31 L r) :
    nativeHochTensorArityGauge31 L r (nativeHochTensorArityGauge31 L r R)=R := by
  obtain ⟨f,rfl⟩ := (nativeHochActualTensorLinear31 L r).surjective R
  simp only [nativeHochTensorArityGauge_actual31,nativeHochActualArityGauge_involutive31]

theorem nativeHochTensorArityGauge_pure31 (R : NativeHochTensorCochains31 L r)
    (s : NativeHochShape31 S x y) (a : nativeHochTuple31 L s) :
    nativeHochTensorArityGauge31 L r R x y s (nativeHochPureTensor31 s a) =
      twist (r-(nativeHochLength31 s : ℤ)) (R x y s (nativeHochPureTensor31 s a)) := by
  obtain ⟨f,rfl⟩ := (nativeHochActualTensorLinear31 L r).surjective R
  let w := nativeHochFill31 L s a
  have h : w.deg+r=nativeHochDeg31 s+r := congrArg (·+r) (nativeHochFill_deg31 s a)
  rw [nativeHochTensorArityGauge_actual31]
  calc
    _ = rawCoeff31 (nativeHochActualArityGauge31 L r f).val w h :=
      nativeHochActualTensor_read31 r (nativeHochActualArityGauge31 L r f) s a
    _ = twist (r-(nativeHochWalkLength31 w : ℤ)) (rawCoeff31 f.val w h) :=
      nativeHochActualArityGauge_read31 f w h
    _ = _ := by
      rw [nativeHochWalkLength_fill31 s a]
      exact congrArg (twist (r-(nativeHochLength31 s : ℤ))) (nativeHochActualTensor_read31 r f s a).symm

#print axioms nativeHochWalkLength_fill31
#print axioms nativeHochTensorArityGauge_actual31
#print axioms nativeHochTensorArityGauge_involutive31
#print axioms nativeHochTensorArityGauge_pure31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
