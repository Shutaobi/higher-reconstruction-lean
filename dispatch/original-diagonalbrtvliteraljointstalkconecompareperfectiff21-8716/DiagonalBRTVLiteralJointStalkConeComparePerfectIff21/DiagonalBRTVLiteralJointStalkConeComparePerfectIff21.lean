import HigherReconstruction.DiagonalBRTVLiteralJointProjectedDoubleConeQAcIso21
import HigherReconstruction.DiagonalBRTVNativePerfectConeLocalization31

/-! The exact native denominator criterion for the original comparison
U = (π_B, -id). No projectivity of an arbitrary J' is inferred from the
supplied pushout, and no converse about localization IsIso is asserted. -/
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

theorem literalJointStalkConeCompare_perfect_iff_shift21 :
    (perfectCone31 R) (literalJointStalkConeCompare21 s (Q:=Q) (T:=T) J' S' top g) ↔
      nativePerfectK31 R (nativeShift31 (object J') 1) := by
  let C : BoundedCoh R := literalJointProjectedDoubleCone21 s (Q:=Q) (T:=T) J' S' top g
  let L : BoundedCoh R := nativeShift31 (object J') 1
  have e : (qAc R).obj C ≅ (qAc R).obj L :=
    literalJointProjectedDoubleConeQAcIso21 s (Q:=Q) (T:=T) J' S' top g
  change nativePerfectK31 R C ↔ nativePerfectK31 R L
  exact nativePerfectK31_iff_of_derivedIso (X:=C) (Y:=L) e

#print axioms literalJointStalkConeCompare_perfect_iff_shift21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
