import HigherReconstruction.DiagonalBRTVActualTransportedRightLiteralCompletedSemilinearComm21
import HigherReconstruction.DiagonalCohomology

/-! Restrict the exact semilinear cochain map of the recorded Z to the
native kernels in each integer degree. No quotient or class map. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian DiagonalMixed PointRecovery PointRecovery.Morita
open Characteristic.Upper (H)
open DiagonalClasses (cycles)
open SYStalk.OmegaCup31
universe u
variable {k K I : Type u} [Field k] [Field K] [Algebra k K] [Fintype I]
  {F : P k I} {b : I → P k I}
local notation "A₀" => P k I
local notation "B₀" => P K I

def actualTransportedRightLiteralCompletedSemilinearCycles21
    (hb : Splits F b)
    (Z : ((ordinary F).model.hull (nativeAllKoszulPrintedPointLabel31 hb)).Obj)
    (j : ℤ) :
    letI : Algebra A₀ B₀ := Z2.originalCompletedCoefficientAlgebra21 k K I
    let g := algebraMap A₀ B₀
    let D := Z2.literalNativeScalarEnd21 Z.val
    let Q₁ := Z2.literalEntryCoeffLabel21 g Z.val
    let E := H (Z2.castProbe Q₁) (Z2.castProbe Q₁)
    cycles D j →ₛₗ[g] cycles E j := by
  letI : Algebra A₀ B₀ := Z2.originalCompletedCoefficientAlgebra21 k K I
  let g := algebraMap A₀ B₀
  let D := Z2.literalNativeScalarEnd21 Z.val
  let Q₁ := Z2.literalEntryCoeffLabel21 g Z.val
  let E := H (Z2.castProbe Q₁) (Z2.castProbe Q₁)
  let m := actualTransportedRightLiteralCompletedSemilinearAt21 (K:=K) hb Z
  change cycles D j →ₛₗ[g] cycles E j
  refine
    { toFun := fun z => ⟨m j z.val, by
        change E.d j (m j z.val) = 0
        have hz : D.d j z.val = 0 := z.property
        calc
          _ = m (j+1) (D.d j z.val) :=
            actualTransportedRightLiteralCompletedSemilinear_comm21 (K:=K) hb Z j z.val
          _ = m (j+1) 0 := congrArg (fun t : D.X (j+1) => m (j+1) t) hz
          _ = 0 := map_zero _⟩
      map_add' := ?_
      map_smul' := ?_ }
  · intro x y
    apply Subtype.ext
    exact (m j).map_add x.val y.val
  · intro a x
    apply Subtype.ext
    exact (m j).map_smulₛₗ a x.val

theorem actualTransportedRightLiteralCompletedSemilinearCycles_val21
    (hb : Splits F b)
    (Z : ((ordinary F).model.hull (nativeAllKoszulPrintedPointLabel31 hb)).Obj)
    (j : ℤ) (z : cycles (Z2.literalNativeScalarEnd21 Z.val) j) :
    letI : Algebra A₀ B₀ := Z2.originalCompletedCoefficientAlgebra21 k K I
    (actualTransportedRightLiteralCompletedSemilinearCycles21 (K:=K) hb Z j z).val =
      actualTransportedRightLiteralCompletedSemilinearAt21 (K:=K) hb Z j z.val := rfl

#print axioms actualTransportedRightLiteralCompletedSemilinearCycles21
#print axioms actualTransportedRightLiteralCompletedSemilinearCycles_val21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
