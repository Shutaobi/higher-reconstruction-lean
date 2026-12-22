import HigherReconstruction.DiagonalBRTVLiteralAmbientScalarClosed31
import HigherReconstruction.DiagonalBRTVLiteralClosedCokerMap31

/-! Restrict ambient multiplication through the actual π on the
literal cokernel of the actual even arrow. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open PointRecovery.Morita FormalDiagonalHessian
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)

theorem onLiteralAmbientScalarCoker31 (Q : Z2.Label F) (p : P k I) :
    s.onLiteralClosedCoker31 (literalAmbientScalarClosed31 (algebraMap k (P k I)) Q p) =
      s.π p • (LinearMap.id : (s.entryCok Q.down).M →ₗ[R] (s.entryCok Q.down).M) := by
  apply LinearMap.ext
  intro x
  change Z2.literalClosedToCoker31 (algebraMap k (P k I))
      (literalAmbientScalarClosed31 (algebraMap k (P k I)) Q p) x =
    s.act (U:=Q.down.cok) (s.π p) x
  rw [literalAmbientScalarClosedCoker31, s.act_eq Q.down.killed] <;> rfl

#print axioms onLiteralAmbientScalarCoker31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
