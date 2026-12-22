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

def literalJointStalkConeWordMatch21 :
    (nativeWordTable31 k Kₚ).Match
      (literalJointRelationStalkCone21 s (Q:=Q) (T:=T) J' S' top g)
      (ordinaryStalkCone31 (M:=s.entryCok Q.down) (N:=s.entryCok T.down) g) := by
  let E := literalJointRelationStalkCone21 s (Q:=Q) (T:=T) J' S' top g
  let C := ordinaryStalkCone31 (M:=s.entryCok Q.down) (N:=s.entryCok T.down) g
  let U : E ⟶ C := literalJointStalkConeCompare21 s (Q:=Q) (T:=T) J' S' top g
  let u := BoundedCoh.ofChain (A:=E) (B:=C) U
  have hC : Kₚ (NativeCone31.cone u.val u.property) :=
    literalJointStalkConeCompare_perfect21 s (Q:=Q) (T:=T) J' S' top g
  let f := wordZeroCycle31 k Kₚ u.val u.property
  let i : wordCycles0_31 k Kₚ C E :=
    ⟨nativeConeInverseWord31 k Kₚ u.val u.property hC,
      LinearMap.mem_ker.mpr (nativeConeInverseWord31_closed k Kₚ u.val u.property hC)⟩
  let F₀ := wordHZeroClass31 k Kₚ E C f
  let I₀ := wordHZeroClass31 k Kₚ C E i
  have hE : wordHZeroComp31 k Kₚ E C E I₀ F₀=wordHZeroIdentity31 k Kₚ E :=
    nativeConeInverse_left31 k Kₚ u.val u.property hC
  have hC' : wordHZeroComp31 k Kₚ C E C F₀ I₀=wordHZeroIdentity31 k Kₚ C :=
    nativeConeInverse_right31 k Kₚ u.val u.property hC
  refine ⟨f,i,?_,?_⟩
  · exact (nativeWordStandardHZeroEquiv31_comp k Kₚ I₀ F₀).symm.trans
      (congrArg (fun z : WordHZero31 k Kₚ E E => nativeWordStandardHZeroEquiv31 k Kₚ E E z) hE)
  · exact (nativeWordStandardHZeroEquiv31_comp k Kₚ F₀ I₀).symm.trans
      (congrArg (fun z : WordHZero31 k Kₚ C C => nativeWordStandardHZeroEquiv31 k Kₚ C C z) hC')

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
