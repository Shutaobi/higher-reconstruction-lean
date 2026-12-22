import HigherReconstruction.DiagonalBRTVLiteralCokerDepthRealizedIso31
import HigherReconstruction.NQDepth

/-! Retain the very same weak regular list on the original scalars,
rather than choosing a new depth witness for the original literal
entry cokernel. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery PointRecovery.Morita
open D5Contact.Formal.Geometry.Fibre.MF.ProbeModel
open FiniteQuotient.Recognition.Periodic

universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) (a : Affine F)
set_option maxRecDepth 4700

include a in
theorem literalEntryCokWeak_onSameBaseList21 (Q : Z2.Factor (P k I) F) (l : List R)
    (hbase : Depth.Weak R l) : Depth.Weak (s.entryCok Q).M l := by
  letI : Algebra (P k I) R := s.π.toRingHom.toAlgebra
  let h := s.literalCokerDepthHyp31 a
  let V := Q.realize
  letI : Module R (Fold.cok V) := modR h V
  letI : Module.Finite R (Fold.cok V) := finR h V
  letI : IsScalarTower (P k I) R (Fold.cok V) :=
    IsScalarTower.of_algebraMap_smul
      (D5Contact.Formal.Geometry.Fibre.MF.ProbeModel.act_eq h (Fold.killed V))
  let E : Fold.cok V ≃ₗ[R] (s.entryCok Q).M := s.literalCokerDepthRealizedIso31 a Q
  have hW : Depth.Weak (Fold.cok V) l := ((originalFrame h V).paired_weak hbase).1
  have hsplit : E.toLinearMap.comp E.symm.toLinearMap = LinearMap.id :=
    LinearMap.ext E.apply_symm_apply
  exact Depth.Trace.retract E.symm.toLinearMap E.toLinearMap hsplit l hW

#print axioms literalEntryCokWeak_onSameBaseList21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
