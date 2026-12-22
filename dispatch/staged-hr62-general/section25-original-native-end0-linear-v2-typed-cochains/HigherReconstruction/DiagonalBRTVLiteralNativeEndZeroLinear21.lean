import HigherReconstruction.DiagonalBRTVLiteralNativeScalarChartRead21
import HigherReconstruction.DiagonalDGAClasses

/-! Read the exact A-valued native End⁰ as the original k-valued parity
chart End⁰, and keep the scalar identity on the same literal label. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open FormalDiagonalHessian DiagonalTower
open Characteristic.Upper (H idP idP_closed)
open DiagonalClasses (cycles cls)
universe u
variable {k I : Type u} [Field k] {F : P k I}
local notation "φ₀" => algebraMap k (P k I)

abbrev literalNativeScalarEnd21 (Q : Label F) := H (castProbe Q) (castProbe Q)

def literalNativeEndScalarCycle21 (Q : Label F) (a : P k I) :
    cycles (literalNativeScalarEnd21 Q) 0 :=
  a • (⟨idP (castProbe Q),idP_closed (castProbe Q)⟩ : cycles (literalNativeScalarEnd21 Q) 0)

private abbrev nativeEndZeroChartChain21 (Q : Label F) :
    Chain (DiagonalTensor.forget φ₀ (literalNativeScalarEnd21 Q)) ((literal φ₀ F).dg.hom Q Q) :=
  (chart φ₀ F).forward.f Q Q

private theorem nativeEndZeroChartChain_quasi21 (Q : Label F) :
    Quasi (nativeEndZeroChartChain21 Q) :=
  (chart φ₀ F).forward.quasi Q Q

private def nativeEndZeroLinearOfChart21 (D : Cochain (P k I)) (K : Cochain k)
    (f : Chain (DiagonalTensor.forget φ₀ D) K) (hf : Quasi f) :
    letI : Module k (DiagonalClasses.H D 0) := Module.compHom _ φ₀
    DiagonalClasses.H D 0 ≃ₗ[k] DiagonalClasses.H K 0 := by
  letI : Module k (DiagonalClasses.H D 0) := Module.compHom _ φ₀
  let E := DiagonalClasses.iso f hf 0
  let e := (DiagonalDGA.reduceH φ₀ D 0).trans E.toAddEquiv
  refine { toEquiv := e.toEquiv
           map_add' := fun (x y : DiagonalClasses.H D 0) => e.map_add' x y
           map_smul' := ?_ }
  intro c x
  change E (DiagonalDGA.reduceH φ₀ D 0 (φ₀ c • x)) =
    c • E (DiagonalDGA.reduceH φ₀ D 0 x)
  rw [DiagonalDGA.reduceH_smul,map_smul]

def literalNativeEndZeroLinear21 (Q : Label F) :=
  nativeEndZeroLinearOfChart21 (literalNativeScalarEnd21 Q) ((literal φ₀ F).dg.hom Q Q)
    (nativeEndZeroChartChain21 Q) (nativeEndZeroChartChain_quasi21 Q)

theorem literalNativeEndZeroLinear_scalarCycle21 (Q : Label F) (a : P k I) :
    literalNativeEndZeroLinear21 Q (cls (literalNativeScalarEnd21 Q) 0
      (literalNativeEndScalarCycle21 Q a)) =
    Table.degreeZero ((literalNativeStrictScalar21 φ₀ F a).z Q) := by
  change DiagonalClasses.iso (nativeEndZeroChartChain21 Q) (nativeEndZeroChartChain_quasi21 Q) 0
    (DiagonalDGA.reduceH φ₀ (literalNativeScalarEnd21 Q) 0
      (cls (literalNativeScalarEnd21 Q) 0 (literalNativeEndScalarCycle21 Q a))) = _
  rw [DiagonalDGA.reduceH_cls,DiagonalClasses.iso_cls]
  apply congrArg (cls ((literal φ₀ F).dg.hom Q Q) 0)
  apply Subtype.ext
  change (chart φ₀ F).e Q Q 0 (a • idP (castProbe Q)) =
    ((literalNativeStrictScalar21 φ₀ F a).z Q).val
  exact (literalNativeStrictScalar_chartModelId21 φ₀ F a Q).symm

#print axioms literalNativeEndZeroLinear21
#print axioms literalNativeEndZeroLinear_scalarCycle21

end HigherReconstruction.PointRecovery.Morita.Z2
end
