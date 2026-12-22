import HigherReconstruction.DiagonalBRTVLiteralJointStalkConeComparePerfect21
import HigherReconstruction.DiagonalBRTVLiteralJointStalkConeRightCompare21
import HigherReconstruction.DiagonalBRTVBoundedQuotientConeInverse31
import HigherReconstruction.DiagonalBRTVNativeWordHZeroFunctor31

/-! A closed degree-zero representative of the actual joint-cone roof
in the original finite-support native Word dg category. The inverse
is the literal p·epsilon_(Cone U)·i on the same denominator U. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita CategoryTheory
open PointRecovery.Morita.Z2 FiniteQuotient.Recognition.Periodic
open BoundedCoh BoundedQuotient SYStalk.StalkBounded

universe u
variable {R k I : Type u} [CommRing R] [Field k] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) {Q T : Z2.Label F}
variable (J' S' : Coh R) (top : Slice R (s.entryCok Q.down).M J'.M S'.M)
variable (g : (s.entryCok Q.down).M →ₗ[R] (s.entryCok T.down).M)
variable [Module.Projective R J'.M]
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

local notation "Kₚ" => nativePerfectK31 R

def literalJointStalkConeWordInverseCycle21 :
    wordCycles0_31 k Kₚ (ordinaryStalkCone31 (M:=s.entryCok Q.down) (N:=s.entryCok T.down) g)
      (literalJointRelationStalkCone21 s (Q:=Q) (T:=T) J' S' top g) := by
  let E := literalJointRelationStalkCone21 s (Q:=Q) (T:=T) J' S' top g
  let C := ordinaryStalkCone31 (M:=s.entryCok Q.down) (N:=s.entryCok T.down) g
  let U : E ⟶ C := literalJointStalkConeCompare21 s (Q:=Q) (T:=T) J' S' top g
  let u := BoundedQuotient.ofChain (A:=E) (B:=C) U
  have hC : Kₚ (NativeCone31.cone u.val u.property) :=
    literalJointStalkConeCompare_perfect21 s (Q:=Q) (T:=T) J' S' top g
  exact ⟨nativeConeInverseWord31 k Kₚ u.val u.property hC,
    LinearMap.mem_ker.mpr (nativeConeInverseWord31_closed k Kₚ u.val u.property hC)⟩

def literalJointStalkConeWordRoofCycle21 :
    wordCycles0_31 k Kₚ (ordinaryStalkCone31 (M:=s.entryCok Q.down) (N:=s.entryCok T.down) g)
      (ordinaryStalkCone31 (M:=s.entryCok Q.down) (N:=J') top.i) := by
  let E := literalJointRelationStalkCone21 s (Q:=Q) (T:=T) J' S' top g
  let C := ordinaryStalkCone31 (M:=s.entryCok Q.down) (N:=s.entryCok T.down) g
  let C' := ordinaryStalkCone31 (M:=s.entryCok Q.down) (N:=J') top.i
  let V : E ⟶ C' := literalJointStalkConeRightCompare21 s (Q:=Q) (T:=T) J' S' top g
  let v := BoundedQuotient.ofChain (A:=E) (B:=C') V
  exact wordCycleComp0_31 k Kₚ C E C' (wordZeroCycle31 k Kₚ v.val v.property)
    (literalJointStalkConeWordInverseCycle21 s (Q:=Q) (T:=T) J' S' top g)

theorem literalJointStalkConeWordInverse_right21 :
    let E := literalJointRelationStalkCone21 s (Q:=Q) (T:=T) J' S' top g
    let C := ordinaryStalkCone31 (M:=s.entryCok Q.down) (N:=s.entryCok T.down) g
    let U : E ⟶ C := literalJointStalkConeCompare21 s (Q:=Q) (T:=T) J' S' top g
    wordHZeroComp31 k Kₚ C E C (wordHZeroChain31 k Kₚ U)
      (wordHZeroClass31 k Kₚ C E (literalJointStalkConeWordInverseCycle21 s (Q:=Q) (T:=T) J' S' top g)) =
      wordHZeroIdentity31 k Kₚ C := by
  let E := literalJointRelationStalkCone21 s (Q:=Q) (T:=T) J' S' top g
  let C := ordinaryStalkCone31 (M:=s.entryCok Q.down) (N:=s.entryCok T.down) g
  let U : E ⟶ C := literalJointStalkConeCompare21 s (Q:=Q) (T:=T) J' S' top g
  let u := BoundedQuotient.ofChain (A:=E) (B:=C) U
  exact nativeConeInverse_right31 k Kₚ u.val u.property
    (literalJointStalkConeCompare_perfect21 s (Q:=Q) (T:=T) J' S' top g)

#print axioms literalJointStalkConeWordInverseCycle21
#print axioms literalJointStalkConeWordRoofCycle21
#print axioms literalJointStalkConeWordInverse_right21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
