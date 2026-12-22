import HigherReconstruction.DiagonalBRTVActualTransportedRightLiteralCompletedSemilinearCycles21

/-! An exact cycle goes to an exact cycle, with the specified incoming
boundary witness sent by the original degree-n semilinear map. No
cohomology quotient is defined here. -/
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
open DiagonalClasses (exacts)
open DiagonalEnriched (boundaries boundary_at)

theorem actualTransportedRightLiteralCompletedSemilinear_exacts21
    (hb : Splits F b)
    (Z : ((ordinary F).model.hull (nativeAllKoszulPrintedPointLabel31 hb)).Obj)
    (n : ℤ) (z : cycles (Z2.literalNativeScalarEnd21 Z.val) (n+1))
    (hz : z ∈ exacts (Z2.literalNativeScalarEnd21 Z.val) (n+1)) :
    letI : Algebra A₀ B₀ := Z2.originalCompletedCoefficientAlgebra21 k K I
    let Q₁ := Z2.literalEntryCoeffLabel21 (algebraMap A₀ B₀) Z.val
    let E := H (Z2.castProbe Q₁) (Z2.castProbe Q₁)
    actualTransportedRightLiteralCompletedSemilinearCycles21 (K:=K) hb Z (n+1) z ∈
      exacts E (n+1) := by
  letI : Algebra A₀ B₀ := Z2.originalCompletedCoefficientAlgebra21 k K I
  let D := Z2.literalNativeScalarEnd21 Z.val
  let Q₁ := Z2.literalEntryCoeffLabel21 (algebraMap A₀ B₀) Z.val
  let E := H (Z2.castProbe Q₁) (Z2.castProbe Q₁)
  let m := actualTransportedRightLiteralCompletedSemilinearAt21 (K:=K) hb Z
  let u : cycles E (n+1) :=
    actualTransportedRightLiteralCompletedSemilinearCycles21 (K:=K) hb Z (n+1) z
  have hz₀ : z.val ∈ boundaries D (n+1) := hz
  obtain ⟨w, hw⟩ := (boundary_at (D:=D) (n:=n) z.val).mp hz₀
  change u.val ∈ boundaries E (n+1)
  apply (boundary_at (D:=E) (n:=n) u.val).mpr
  have hd : E.d n (m n w) = m (n+1) (D.d n w) :=
    actualTransportedRightLiteralCompletedSemilinear_comm21 (K:=K) hb Z n w
  have hu : u.val = m (n+1) z.val :=
    actualTransportedRightLiteralCompletedSemilinearCycles_val21 (K:=K) hb Z (n+1) z
  exact ⟨m n w, hd.trans ((congrArg (fun t : D.X (n+1) => m (n+1) t) hw).trans hu.symm)⟩

#print axioms actualTransportedRightLiteralCompletedSemilinear_exacts21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
