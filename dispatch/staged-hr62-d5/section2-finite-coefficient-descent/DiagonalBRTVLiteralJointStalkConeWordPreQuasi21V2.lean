import HigherReconstruction.DiagonalBRTVLiteralJointStalkConeWordRoof21
import HigherReconstruction.DiagonalBRTVLiteralJointStalkConeComparePerfect21
import HigherReconstruction.DiagonalBRTVBoundedQuotientConeInverse31
import HigherReconstruction.DiagonalBRTVNativeWordTableHZeroComparison31
import HigherReconstruction.DiagonalEnhancementAction

/-! In the same original Word table, precomposition by the actual
denominator U is quasi in every degree. Both arrows in the Match
are specified cycles: the zero word of U and its literal cone
inverse, not arbitrary picks of H⁰ representatives. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita CategoryTheory DiagonalTower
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

private def nativeJointWordMatchOfClasses21 (k : Type u) [Field k] [Algebra k R]
    (K : BoundedCoh R → Prop) {A B : BoundedCoh R}
    (f : wordCycles0_31 k K A B) (i : wordCycles0_31 k K B A)
    (hA : wordHZeroComp31 k K A B A (wordHZeroClass31 k K B A i) (wordHZeroClass31 k K A B f)
      = wordHZeroIdentity31 k K A)
    (hB : wordHZeroComp31 k K B A B (wordHZeroClass31 k K A B f) (wordHZeroClass31 k K B A i)
      = wordHZeroIdentity31 k K B) :
    (nativeWordTable31 k K).Match A B := by
  refine ⟨f,i,?_,?_⟩
  · exact (nativeWordStandardHZeroEquiv31_comp k K
      (wordHZeroClass31 k K B A i) (wordHZeroClass31 k K A B f)).symm.trans
        (congrArg (fun x : WordHZero31 k K A A => nativeWordStandardHZeroEquiv31 k K A A x) hA)
  · exact (nativeWordStandardHZeroEquiv31_comp k K
      (wordHZeroClass31 k K A B f) (wordHZeroClass31 k K B A i)).symm.trans
        (congrArg (fun x : WordHZero31 k K B B => nativeWordStandardHZeroEquiv31 k K B B x) hB)

def literalJointStalkConeWordMatch21 :=
  let E := literalJointRelationStalkCone21 s (Q:=Q) (T:=T) J' S' top g
  let C := ordinaryStalkCone31 (M:=s.entryCok Q.down) (N:=s.entryCok T.down) g
  let U : E ⟶ C := literalJointStalkConeCompare21 s (Q:=Q) (T:=T) J' S' top g
  let u := BoundedCoh.ofChain (A:=E) (B:=C) U
  nativeJointWordMatchOfClasses21 k Kₚ (wordZeroCycle31 k Kₚ u.val u.property)
    (literalJointStalkConeWordInverseCycle21 s (Q:=Q) (T:=T) J' S' top g)
    (nativeConeInverse_left31 k Kₚ u.val u.property
      (literalJointStalkConeCompare_perfect21 s (Q:=Q) (T:=T) J' S' top g))
    (literalJointStalkConeWordInverse_right21 s (Q:=Q) (T:=T) J' S' top g)

theorem literalJointStalkConeWord_preQuasi21 (X : BoundedCoh R) :
    let E := literalJointRelationStalkCone21 s (Q:=Q) (T:=T) J' S' top g
    let C := ordinaryStalkCone31 (M:=s.entryCok Q.down) (N:=s.entryCok T.down) g
    let U : E ⟶ C := literalJointStalkConeCompare21 s (Q:=Q) (T:=T) J' S' top g
    let u := BoundedCoh.ofChain (A:=E) (B:=C) U
    Quasi ((nativeWordTable31 k Kₚ).pre X (wordZeroCycle31 k Kₚ u.val u.property)) :=
  (literalJointStalkConeWordMatch21 s (Q:=Q) (T:=T) J' S' top g).pre_quasi X

#print axioms literalJointStalkConeWordMatch21
#print axioms literalJointStalkConeWord_preQuasi21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
