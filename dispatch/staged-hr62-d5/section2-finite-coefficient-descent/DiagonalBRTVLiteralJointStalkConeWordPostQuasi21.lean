import HigherReconstruction.DiagonalBRTVLiteralJointStalkConeComparePerfect21
import HigherReconstruction.DiagonalBRTVNativeBoundedZeroCones31
import HigherReconstruction.DiagonalBRTVNativeBoundedZeroIngress31
import HigherReconstruction.DiagonalBRTVTestContractibleConeInvert31

/-! Postcomposition by the same perfect-denominator U is a
quasi-isomorphism in every degree of the actual native Word Hom
from any original bounded coherent object. Its cone test is the
literal split bounded cone pushed along the actual zero-word ingress. -/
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

theorem literalJointStalkConeWord_postQuasi21 (X : BoundedCoh R) :
    let E := literalJointRelationStalkCone21 s (Q:=Q) (T:=T) J' S' top g
    let C := ordinaryStalkCone31 (M:=s.entryCok Q.down) (N:=s.entryCok T.down) g
    let U : E ⟶ C := literalJointStalkConeCompare21 s (Q:=Q) (T:=T) J' S' top g
    let u := BoundedQuotient.ofChain (A:=E) (B:=C) U
    Quasi ((nativeWordTable31 k Kₚ).post X (wordZeroCycle31 k Kₚ u.val u.property)) := by
  let E := literalJointRelationStalkCone21 s (Q:=Q) (T:=T) J' S' top g
  let C := ordinaryStalkCone31 (M:=s.entryCok Q.down) (N:=s.entryCok T.down) g
  let U : E ⟶ C := literalJointStalkConeCompare21 s (Q:=Q) (T:=T) J' S' top g
  let u := BoundedQuotient.ofChain (A:=E) (B:=C) U
  let Z := NativeCone31.cone u.val u.property
  let j := nativeBoundedZeroIngress31 k Kₚ
  let c := nativeBoundedZeroConeTest31 k Kₚ u.val u.property
  let t := j.pushTest c
  have ht : t.represents :=
    (j.pushSplit (nativeBoundedZeroConeSplit31 k Kₚ u.val u.property)).represents
  have hZ : Kₚ Z := literalJointStalkConeCompare_perfect21 s (Q:=Q) (T:=T) J' S' top g
  exact t.postQuasi_of_contraction31 ht (epsilonWord31 k Kₚ Z hZ)
    (nativeWordTable31_epsilon_d k Kₚ Z hZ) X

#print axioms literalJointStalkConeWord_postQuasi21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
