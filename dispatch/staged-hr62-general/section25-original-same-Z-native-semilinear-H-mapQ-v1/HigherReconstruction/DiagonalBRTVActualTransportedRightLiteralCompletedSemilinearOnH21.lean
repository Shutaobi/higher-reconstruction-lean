import HigherReconstruction.DiagonalBRTVActualTransportedRightLiteralCompletedSemilinearExacts21
import Mathlib.LinearAlgebra.Quotient.Basic

/-! The map induced by the actual same-Z semilinear cycle map on the
native quotient cycles/exacts. The exactness gate is 9873, and no
comparison with another action on cohomology is made here. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian DiagonalMixed PointRecovery PointRecovery.Morita
open Characteristic.Upper (H)
open DiagonalClasses (cycles exacts)
open SYStalk.OmegaCup31
universe u
variable {k K I : Type u} [Field k] [Field K] [Algebra k K] [Fintype I]
  {F : P k I} {b : I → P k I}
local notation "A₀" => P k I
local notation "B₀" => P K I

def actualTransportedRightLiteralCompletedSemilinearOnH21
    (hb : Splits F b)
    (Z : ((ordinary F).model.hull (nativeAllKoszulPrintedPointLabel31 hb)).Obj)
    (n : ℤ) :
    letI : Algebra A₀ B₀ := Z2.originalCompletedCoefficientAlgebra21 k K I
    let g := algebraMap A₀ B₀
    let D := Z2.literalNativeScalarEnd21 Z.val
    let Q₁ := Z2.literalEntryCoeffLabel21 g Z.val
    let E := H (Z2.castProbe Q₁) (Z2.castProbe Q₁)
    DiagonalClasses.H D (n+1) →ₛₗ[g] DiagonalClasses.H E (n+1) := by
  letI : Algebra A₀ B₀ := Z2.originalCompletedCoefficientAlgebra21 k K I
  let g := algebraMap A₀ B₀
  let D := Z2.literalNativeScalarEnd21 Z.val
  let Q₁ := Z2.literalEntryCoeffLabel21 g Z.val
  let E := H (Z2.castProbe Q₁) (Z2.castProbe Q₁)
  let m : cycles D (n+1) →ₛₗ[g] cycles E (n+1) :=
    actualTransportedRightLiteralCompletedSemilinearCycles21 (K:=K) hb Z (n+1)
  let p := exacts D (n+1)
  let q := exacts E (n+1)
  have hm : p ≤ q.comap m := by
    intro z hz
    change m z ∈ q
    exact actualTransportedRightLiteralCompletedSemilinear_exacts21 (K:=K) hb Z n z hz
  change DiagonalClasses.H D (n+1) →ₛₗ[g] DiagonalClasses.H E (n+1)
  exact p.mapQ q m hm

#print axioms actualTransportedRightLiteralCompletedSemilinearOnH21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
