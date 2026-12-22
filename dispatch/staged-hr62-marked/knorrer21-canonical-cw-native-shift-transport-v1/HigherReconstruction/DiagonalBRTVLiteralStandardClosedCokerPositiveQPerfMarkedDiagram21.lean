import HigherReconstruction.DiagonalBRTVLiteralFixedStableRowsQPerfBivariantDiagram21
import HigherReconstruction.DiagonalBRTVLiteralNativeAndSuppliedCokerRows21
import HigherReconstruction.DiagonalBRTVLiteralSignedShiftNewQuotientCompare21

/-! Specify the real projective middle J_Q, the literal standard cone
Coker and the very same original shifted Coker in the verified
positive localization diagram. Neither an alternate middle nor a
geometric distinguishedness premise is used. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita
open PointRecovery.Morita.Z2 FiniteQuotient.Recognition.Periodic
open BoundedCoh SYStalk.StalkBounded

universe u
variable {R k I : Type u} [CommRing R] [Field k] [Fintype I] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) {Q T : Z2.Label F}
variable (a : (Z2.literal (algebraMap k (P k I)) F).dg.ZMap Q T 0)

def literalStandardClosedCokerPositiveQPerfMarkedDiagram21 (aAff : Affine F) :=
  letI : Module.Projective R (s.literalShiftFreeCoh31 Q.down).M :=
    literalShiftFreeCoh_projective21 s Q.down
  let h := literalNativeClosedCokerBottomSlice_reads21 s a aAff.nonzerodivisor
  literalFixedStableRowsQPerfDiagram21 s (Q:=Q) (T:=T)
    (s.literalShiftFreeCoh31 Q.down)
    (s.entryCok (literalStandardConeOfClosed21 (algebraMap k (P k I)) a).down)
    (s.entryCok (Factor.literalSuspendFactor31 Q.down))
    (literalSignedShiftSlice21 s Q aAff)
    (literalNativeClosedCokerBottomSlice21 s a aAff.nonzerodivisor)
    (s.onLiteralClosedCoker31 a) (literalStandardClosedCokerBottomR21 s a) h.1 h.2

#print axioms literalStandardClosedCokerPositiveQPerfMarkedDiagram21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
