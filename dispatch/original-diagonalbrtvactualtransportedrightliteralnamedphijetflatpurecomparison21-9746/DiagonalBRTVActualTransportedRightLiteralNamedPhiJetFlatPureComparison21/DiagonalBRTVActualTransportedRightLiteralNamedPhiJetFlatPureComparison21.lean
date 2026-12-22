import HigherReconstruction.DiagonalBRTVActualTransportedRightLiteralConstantNamedPhiReducedClass21
import HigherReconstruction.DiagonalBRTVActualTransportedRightLiteralFlatRightActionPure21

/-! One pure class at the same recorded Z. Apply the original reduceH
only to the unreduced right-action proof, and compose it with the exact
pure Φ read. No assertion on other classes or on the whole cohomology. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian DiagonalMixed PointRecovery PointRecovery.Morita
open ContactDescent.Disk SYStalk.OmegaCup31
open DiagonalClasses (cycles)
universe u
variable {k K I : Type u} [Field k] [Field K] [Algebra k K] [Fintype I]
  {F : P k I} {b : I → P k I}
local notation "A₀" => P k I
local notation "B₀" => P K I

def actualTransportedRightLiteralNamedPhiJetFlatPureComparisonWitness21
    [DecidableEq I] (hb : Splits F b)
    (Z : ((ordinary F).model.hull (nativeAllKoszulPrintedPointLabel31 hb)).Obj)
    (r : ℕ) (n : ℤ)
    (m : Module (Layer k I r) (DiagonalClasses.H (Z2.literalNativeScalarEnd21 Z.val) (n+1)))
    (c : K) (z : cycles (Z2.literalNativeScalarEnd21 Z.val) (n+1)) :=
  let D := Z2.literalNativeScalarEnd21 Z.val
  let φ := algebraMap k A₀
  let M := DiagonalClasses.H D (n+1)
  letI : Module (Layer k I r) M := m
  letI : Module k M := Module.compHom M φ
  letI : Algebra A₀ B₀ := Z2.originalCompletedCoefficientAlgebra21 k K I
  fun (hA : IsScalarTower A₀ (Layer k I r) M) (hk : IsScalarTower k (Layer k I r) M)
      (flat : Module.Flat A₀ B₀) =>
    let S := Z2.literalNativeCompletedEndConstantReadIndex21 (K:=K)
      (show Z2.Label F from Z.val)
    let hΦ := @PLift.down _ (actualTransportedRightLiteralConstantNamedPhiReducedClassWitness21
      (K:=K) hb Z (n+1) c z)
    let hR := @PLift.down _ (actualTransportedRightLiteralFlatRightActionPureWitness21
      (K:=K) hb Z r n m c z hA hk flat)
    let hρ := congrArg
      (fun y : DiagonalClasses.H S.target (n+1) =>
        DiagonalDGA.reduceH S.targetScalar S.target (n+1) y) hR
    PLift.up (Eq.trans hΦ (Eq.symm hρ))

#print axioms actualTransportedRightLiteralNamedPhiJetFlatPureComparisonWitness21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
