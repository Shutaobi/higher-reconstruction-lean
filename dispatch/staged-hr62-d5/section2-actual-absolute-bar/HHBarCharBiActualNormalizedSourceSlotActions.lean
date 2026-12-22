import HigherReconstruction.HHBarCharBiActualNormalizedSlotProducts
import HigherReconstruction.HHBarCharBiActualTopEnvelopeModule
import HigherReconstruction.HHBarCharBiMiddleGeneratorRestriction

/-! The two action equations for the normalized source cell of the very
same top module, at its original unit-framed middle word. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar

open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open DiagonalTower DiagonalDGA DiagonalRight DiagonalOrdinary DiagonalWeights
  FormalDiagonalHessian

universe u v
variable {k : Type u} [Field k] {A I : Type v} [Fintype I] {g : A → ℤ}
variable {D : RawDG k g} {B : DiagonalDGA.Algebra.{u,max u v} k} (F : Frame D B)
variable {b : I → P k I} (α : Morphism (RingHom.id k) B (ordinaryAlgebra b))
variable (hi : ∀ q, Function.Injective (α.f.app q))

theorem actualNormalizedSourceUnitCell_right (n : ℕ) {s t r q u : ℤ}
    (h : s+t+r=q) (w : (actualMiddleComplex D n).X s)
    (c : B.c.X t) (a : B.c.X r) (x : B.c.X u) :
    actualTopEnvelopeAct F α hi n (rfl : q+u=q+u) (actualAbsoluteRightSlot x)
      (twist (r*(s+t)) (actualTopEnvelopeAct F α hi n (show s+(t+r)=q by omega)
        (actualNormalizedSlotTensor rfl c a) (frameActualMiddleAt D F.unit n s w))) =
    twist (r*(s+(t+u))) (actualTopEnvelopeAct F α hi n (show s+((t+u)+r)=q+u by omega)
      (actualNormalizedSlotTensor rfl (B.m rfl c x) a) (frameActualMiddleAt D F.unit n s w)) := by
  let z := frameActualMiddleAt D F.unit n s w
  have ha : actualTopEnvelopeAct F α hi n (rfl : q+u=q+u) (actualAbsoluteRightSlot x)
      (actualTopEnvelopeAct F α hi n (show s+(t+r)=q by omega) (actualNormalizedSlotTensor rfl c a) z) =
      actualTopEnvelopeAct F α hi n (show s+((t+r)+u)=q+u by omega)
        ((enveloped α hi).m rfl (actualNormalizedSlotTensor rfl c a) (actualAbsoluteRightSlot x)) z :=
    act_assoc (X:=()) (Y:=()) (Z:=()) (actualTopEnvelopeModule F α hi n)
      (by omega) rfl (by omega) z (actualNormalizedSlotTensor rfl c a) (actualAbsoluteRightSlot x)
  change actualTopEnvelopeAct F α hi n (rfl : q+u=q+u) (actualAbsoluteRightSlot x)
      (twist (r*(s+t)) (actualTopEnvelopeAct F α hi n (show s+(t+r)=q by omega)
        (actualNormalizedSlotTensor rfl c a) z)) = _
  simp only [twist_map]
  rw [ha,actualNormalizedSlotTensor_mul_right,twist_outer,← twist_sum]
  rw [show r*(s+t)+r*u=r*(s+(t+u)) by ring]

theorem actualNormalizedSourceUnitCell_left (n : ℕ) {s t r q u : ℤ}
    (h : s+t+r=q) (w : (actualMiddleComplex D n).X s)
    (c : B.c.X t) (a : B.c.X r) (y : B.c.X u) :
    actualTopEnvelopeAct F α hi n (rfl : q+u=q+u) (actualAbsoluteLeftSlot y)
      (twist (r*(s+t)) (actualTopEnvelopeAct F α hi n (show s+(t+r)=q by omega)
        (actualNormalizedSlotTensor rfl c a) (frameActualMiddleAt D F.unit n s w))) =
    twist (u*q) (twist ((u+r)*(s+t))
      (actualTopEnvelopeAct F α hi n (show s+(t+(u+r))=q+u by omega)
        (actualNormalizedSlotTensor rfl c (B.m rfl y a)) (frameActualMiddleAt D F.unit n s w))) := by
  let z := frameActualMiddleAt D F.unit n s w
  have ha : actualTopEnvelopeAct F α hi n (rfl : q+u=q+u) (actualAbsoluteLeftSlot y)
      (actualTopEnvelopeAct F α hi n (show s+(t+r)=q by omega) (actualNormalizedSlotTensor rfl c a) z) =
      actualTopEnvelopeAct F α hi n (show s+((t+r)+u)=q+u by omega)
        ((enveloped α hi).m rfl (actualNormalizedSlotTensor rfl c a) (actualAbsoluteLeftSlot y)) z :=
    act_assoc (X:=()) (Y:=()) (Z:=()) (actualTopEnvelopeModule F α hi n)
      (by omega) rfl (by omega) z (actualNormalizedSlotTensor rfl c a) (actualAbsoluteLeftSlot y)
  change actualTopEnvelopeAct F α hi n (rfl : q+u=q+u) (actualAbsoluteLeftSlot y)
      (twist (r*(s+t)) (actualTopEnvelopeAct F α hi n (show s+(t+r)=q by omega)
        (actualNormalizedSlotTensor rfl c a) z)) = _
  simp only [twist_map]
  rw [ha,actualNormalizedSlotTensor_mul_left,twist_outer,← twist_sum,← twist_sum]
  apply twist_same
  · rw [show u*q+(u+r)*(s+t)=r*(s+t)+r*u+2*(u*(s+t)) by rw [← h]; ring]
    omega
  · rfl

#print axioms actualNormalizedSourceUnitCell_right
#print axioms actualNormalizedSourceUnitCell_left
end HigherReconstruction.Characteristic.DiagonalBar
