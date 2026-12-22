import HigherReconstruction.DiagonalBRTVActualTransportedRightLiteralCompletedSemilinearPhiRead21
import HigherReconstruction.DiagonalBRTVActualTransportedRightLiteralConstantCoefficientPureMul21

/-! Signed multiplication on two original End cochains after restriction
to 1 tensor x in the same completed refold. Use the original Φ product
only at the two constants 1. There is no cohomology assertion. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian DiagonalMixed PointRecovery PointRecovery.Morita
open Characteristic.Upper (Ar op)
open SYStalk.OmegaCup31
open scoped TensorProduct
universe u
variable {k K I : Type u} [Field k] [Field K] [Algebra k K] [Fintype I]
  {F : P k I} {b : I → P k I}
local notation "A₀" => P k I
local notation "B₀" => P K I

theorem actualTransportedRightLiteralCompletedSemilinear_mul21
    (hb : Splits F b)
    (Z : ((ordinary F).model.hull (nativeAllKoszulPrintedPointLabel31 hb)).Obj)
    {i j n : ℤ} (e : i+j=n)
    (x : Ar (Z2.castProbe Z.val) (Z2.castProbe Z.val) i)
    (y : Ar (Z2.castProbe Z.val) (Z2.castProbe Z.val) j) :
    letI : Algebra A₀ B₀ := Z2.originalCompletedCoefficientAlgebra21 k K I
    let Q₁ := Z2.literalEntryCoeffLabel21 (algebraMap A₀ B₀) Z.val
    let f (r : ℤ) (w : Ar (Z2.castProbe Z.val) (Z2.castProbe Z.val) r) :
        Ar (Z2.castProbe Q₁) (Z2.castProbe Q₁) r :=
      actualTransportedRightLiteralCompletedSemilinearAt21 (K:=K) hb Z r w
    f n (op e x y) = op e (f i x) (f j y) := by
  letI : Algebra A₀ B₀ := Z2.originalCompletedCoefficientAlgebra21 k K I
  let Q₁ := Z2.literalEntryCoeffLabel21 (algebraMap A₀ B₀) Z.val
  let X := DiagonalTensor.forget (algebraMap k A₀) (Z2.literalNativeScalarEnd21 Z.val)
  let p := actualTransportedRightLiteralConstantCoefficientChain21 (K:=K) hb Z
  let v (r : ℤ) (a : K) (w : X.X r) : Ar (Z2.castProbe Q₁) (Z2.castProbe Q₁) r :=
    p.val.app r (a ⊗ₜ[k] w)
  let f (r : ℤ) (w : Ar (Z2.castProbe Z.val) (Z2.castProbe Z.val) r) :
      Ar (Z2.castProbe Q₁) (Z2.castProbe Q₁) r :=
    actualTransportedRightLiteralCompletedSemilinearAt21 (K:=K) hb Z r w
  have hv (r : ℤ) (w : Ar (Z2.castProbe Z.val) (Z2.castProbe Z.val) r) :
      v r 1 (show X.X r from w) = f r w :=
    actualTransportedRightLiteralCompletedSemilinear_phiOne21 (K:=K) hb Z r w
  have hp : v n ((1 : K)*1) (show X.X n from op e x y) =
      op e (v i 1 (show X.X i from x)) (v j 1 (show X.X j from y)) :=
    actualTransportedRightLiteralConstantCoefficient_pure_mul21 (K:=K) hb Z e 1 1 x y
  rw [one_mul] at hp
  have hleft := congrArg
    (fun t : Ar (Z2.castProbe Q₁) (Z2.castProbe Q₁) i =>
      op e t (v j 1 (show X.X j from y))) (hv i x)
  have hright := congrArg
    (fun t : Ar (Z2.castProbe Q₁) (Z2.castProbe Q₁) j =>
      op e (f i x) t) (hv j y)
  change f n (op e x y) = op e (f i x) (f j y)
  exact (hv n (op e x y)).symm.trans (hp.trans (hleft.trans hright))

#print axioms actualTransportedRightLiteralCompletedSemilinear_mul21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
