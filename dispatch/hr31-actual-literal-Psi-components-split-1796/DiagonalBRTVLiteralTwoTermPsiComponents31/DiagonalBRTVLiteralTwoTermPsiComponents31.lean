import HigherReconstruction.DiagonalBRTVLiteralKoszulModule31

/-! The two concrete components of d+h with all cone modules pinned.
This deliberately avoids elaborating a multilevel product/cokernel
typeclass search to infer the source and target of the d reader. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open FormalDiagonalHessian PointRecovery.Morita BoundedCoh
open SYStalk.StalkBounded
universe u
variable {k I : Type u} [Field k] {F : P k I}
set_option maxHeartbeats 750000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

abbrev twoTermPsiDComponent31 (Q : Z2.Label F) :
    (literalKoszulComplex31 Q).cochain.X (-1) →ₗ[P k I] (literalKoszulComplex31 Q).cochain.X 0 :=
  (literalKoszulComplex31 Q).cochain.d (-1)

abbrev twoTermPsiHComponent31 (Q : Z2.Label F) :
    (literalKoszulComplex31 Q).cochain.X 0 →ₗ[P k I] (literalKoszulComplex31 Q).cochain.X (-1) :=
  (literalKoszulModule31 Q).h 0

theorem twoTermPsiDComponent31_read (Q : Z2.Label F)
    (z : (literalKoszulComplex31 Q).cochain.X (-1)) :
    literalKoszulZero31 Q (twoTermPsiDComponent31 Q z) =
      Q.down.d₁ (literalKoszulMinusOne31 Q z) :=
  ordinaryStalkCone31_d_read (R:=P k I) (M:=literalKoszulOdd31 Q) (N:=literalKoszulEven31 Q) Q.down.d₁ z

theorem twoTermPsiHComponent31_read (Q : Z2.Label F)
    (z : (literalKoszulComplex31 Q).cochain.X 0) :
    literalKoszulMinusOne31 Q (twoTermPsiHComponent31 Q z) =
      Q.down.d₀ (literalKoszulZero31 Q z) :=
  (congrArg (literalKoszulMinusOne31 Q) (literalKoszulH_zero31 Q z)).trans
    ((literalKoszulMinusOne31 Q).apply_symm_apply _)

#print axioms twoTermPsiDComponent31_read
#print axioms twoTermPsiHComponent31_read
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
