import HigherReconstruction.DiagonalBRTVLiteralShiftCoh31
import HigherReconstruction.DiagonalBRTVLiteralShiftCokerExact31

/-! The P-exact suspension remains exact for these same actual maps
on the original quotient fibre R. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery PointRecovery.Morita
open PointRecovery.Morita.Z2
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) (Q : Z2.Factor (P k I) F)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

theorem literalShiftInclR_injective31 (h : Function.Injective Q.d₀) :
    Function.Injective (literalShiftInclR31 s Q) :=
  Factor.literalShiftIncl_inj31 Q h

theorem literalShiftProjR_surjective31 : Function.Surjective (literalShiftProjR31 s Q) :=
  Factor.literalShiftProj_surj31 Q

theorem literalShiftCoh_exact31 (z : (s.literalShiftFreeCoh31 Q).M) :
    literalShiftProjR31 s Q z = 0 ↔ ∃ x, literalShiftInclR31 s Q x = z :=
  Factor.literalShiftCoker_exact31 Q z

#print axioms literalShiftInclR_injective31
#print axioms literalShiftProjR_surjective31
#print axioms literalShiftCoh_exact31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
