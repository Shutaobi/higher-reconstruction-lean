import HigherReconstruction.DiagonalBRTVLiteralJointProjectedDoubleConeQAcIso21
import HigherReconstruction.DiagonalBRTVNativePerfectIntegralShift31
import HigherReconstruction.DiagonalBRTVActualSYReferenceProjectiveStalk31

/-! The exact joint-to-plain arrow U is a native perfect-cone
denominator when this very original J' is projective. The assertion
concerns qPerf(qAc(U)), not invertibility of U in qAc or Dist repletion. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita CategoryTheory
open PointRecovery.Morita.Z2 FiniteQuotient.Recognition.Periodic
open BoundedCoh SYStalk.StalkBounded

universe u
variable {R k I : Type u} [CommRing R] [Field k] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) {Q T : Z2.Label F}
variable (J' S' : Coh R) (top : Slice R (s.entryCok Q.down).M J'.M S'.M)
variable (g : (s.entryCok Q.down).M →ₗ[R] (s.entryCok T.down).M)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

variable [Module.Projective R J'.M]

theorem literalJointStalkConeCompare_perfect21 :
    (perfectCone31 R) (literalJointStalkConeCompare21 s (Q:=Q) (T:=T) J' S' top g) := by
  let C : BoundedCoh R := literalJointProjectedDoubleCone21 s (Q:=Q) (T:=T) J' S' top g
  let L : BoundedCoh R := nativeShift31 (object J') 1
  have hL : nativePerfectK31 R L :=
    nativePerfectK_shift31 1 (projectiveCoherentStalk_nativePerfect31 J')
  have e : (qAc R).obj C ≅ (qAc R).obj L :=
    literalJointProjectedDoubleConeQAcIso21 s (Q:=Q) (T:=T) J' S' top g
  change nativePerfectK31 R C
  exact (nativePerfectK31_iff_of_derivedIso (X:=C) (Y:=L) e).mpr hL

theorem literalJointStalkConeCompare_qPerfIsIso21 :
    IsIso ((qPerf31 R).map ((qAc R).map
      (literalJointStalkConeCompare21 s (Q:=Q) (T:=T) J' S' top g))) :=
  qPerf31_inverts_native
    (literalJointStalkConeCompare21 s (Q:=Q) (T:=T) J' S' top g)
    (literalJointStalkConeCompare_perfect21 s (Q:=Q) (T:=T) J' S' top g)

#print axioms literalJointStalkConeCompare_perfect21
#print axioms literalJointStalkConeCompare_qPerfIsIso21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
