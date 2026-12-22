import HigherReconstruction.HHBarCharBiActualHomogeneousUnitRead
import HigherReconstruction.HHBarCharBiActualNormalizedRightTensorWitness

/-! The raw extension commutes with the right generator on an actual
signed Finsupp atom. Its outgoing degree is the original atom degree
plus the right-letter degree, not a renamed source or target. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarVariation
  HigherReconstruction.BarCoderivation HigherReconstruction.BarMarked HigherReconstruction.HHBarMap
open DiagonalTower DiagonalDGA DiagonalRight DiagonalOrdinary DiagonalWeights
  DiagonalTensor FormalDiagonalHessian

universe u v
variable {k : Type u} [Field k] {A I : Type v} [Fintype I] {g : A → ℤ}
variable {D : RawDG k g} {B : DiagonalDGA.Algebra.{u,max u v} k} (F : Frame D B)
variable {b : I → P k I} (α : Morphism (RingHom.id k) B (ordinaryAlgebra b))
variable (hi : ∀ j, Function.Injective (α.f.app j))
variable (N : ModuleR (enveloped α hi).source)

private theorem sourceTensorDegree (n : ℕ) {s t r d q : ℤ}
    (e : t+r=d) (h : s+d=q) (h' : s+(t+r)=q) (c : B.c.X t) (a : B.c.X r)
    (z : (actualTopLengthComplex D n).X s) :
    actualTopEnvelopeAct F α hi n h (actualNormalizedSlotTensor e c a) z =
      actualTopEnvelopeAct F α hi n h' (actualNormalizedSlotTensor rfl c a) z := by
  cases e
  rfl

theorem extendActualMiddleEnvelope_normalizedAtom_right (n : ℕ) (p : ℤ) {q u : ℤ}
    (f : ∀ j : ℤ, (actualMiddleComplex D n).X j →ₗ[k] (N.c ()).X (p+j))
    (a c : A) (w : List A) (hw : w.length=n)
    (e : (g a+1)+degree g w+(g c+1)=q) (x : B.c.X u) :
    let v : (actualTopLengthComplex D n).X q := e ▸ actualNormalizedAtomTopCell D n a c w hw
    extendActualMiddleEnvelope F N n p (q+u) f
        (actualTopEnvelopeAct F α hi n rfl (actualAbsoluteRightSlot x) v) =
      N.act (X:=()) (Y:=()) (p+q) u (p+(q+u)) (by omega) (actualAbsoluteRightSlot x)
        (extendActualMiddleEnvelope F N n p q f v) := by
  cases e
  let r := g a+1
  let s := degree g w
  let t := g c+1
  let q := r+s+t
  have h : s+t+r=q := by dsimp only [q]; omega
  have h' : s+(t+u)+r=q+u := by omega
  let a₀ : B.c.X r := actualFrameAtom F a
  let c₀ : B.c.X t := actualFrameAtom F c
  let c₁ : B.c.X (t+u) := B.m rfl c₀ x
  let w₀ : (actualMiddleComplex D n).X s := actualMiddleWord D n w hw
  let z := frameActualMiddleAt D F.unit n s w₀
  let v := actualNormalizedAtomTopCell D n a c w hw
  let v' := actualHomogeneousSourceCell F α hi n h' a₀ w₀ c₁
  let R := actualAbsoluteRightSlot (A:=B) x
  let T₀ := actualNormalizedSlotTensor (A:=B) (rfl : t+r=t+r) c₀ a₀
  let η : (t+u)+r=(t+r)+u := by omega
  let T₁ := actualNormalizedSlotTensor (A:=B) η c₁ a₀
  let act := actualTopEnvelopeAct F α hi n (rfl : q+u=q+u) R
  let old := actualTopEnvelopeAct F α hi n (show s+(t+r)=q by omega) T₀
  let more := actualTopEnvelopeAct F α hi n (show s+((t+r)+u)=q+u by omega)
  have ha : actualHomogeneousSourceCell F α hi n h a₀ w₀ c₀=v :=
    actualHomogeneousSourceCell_atoms F α hi n a c w hw
  have hv : v = twist (r*(s+t)) (old z) :=
    ha.symm.trans (actualHomogeneousSourceCell_twistRead F α hi n h a₀ w₀ c₀)
  have ha' : v' = twist (r*(s+(t+u)))
      (actualTopEnvelopeAct F α hi n (show s+((t+u)+r)=q+u by omega)
        (actualNormalizedSlotTensor rfl c₁ a₀) z) :=
    actualHomogeneousSourceCell_twistRead F α hi n h' a₀ w₀ c₁
  have hc : act (old z) = more ((enveloped α hi).m rfl T₀ R) z :=
    act_assoc (X:=()) (Y:=()) (Z:=()) (actualTopEnvelopeModule F α hi n)
      (by omega) rfl (by omega) z T₀ R
  have hm : (enveloped α hi).m rfl T₀ R = twist (r*u) T₁ :=
    actualNormalizedSlotTensor_mul_right α hi rfl rfl c₀ a₀ x
  have action : act v = v' := by
    rw [hv,ha',twist_map,hc,hm,twist_outer,← twist_sum]
    rw [show r*(s+t)+r*u=r*(s+(t+u)) by ring]
    exact congrArg (DiagonalWeights.twist (r*(s+(t+u))))
      (sourceTensorDegree F α hi n η (by omega) (by omega) c₁ a₀ z)
  let L := extendActualMiddleEnvelope F N n p q f
  let L' := extendActualMiddleEnvelope F N n p (q+u) f
  let J := N.act (X:=()) (Y:=()) (p+q) u (p+(q+u)) (by omega) R
  have read : L v = actualNormalizedSlotValue N p h rfl (f s w₀) c₀ a₀ :=
    (congrArg L ha.symm).trans
      (extendActualMiddleEnvelope_homogeneousCell F α hi N n p h f a₀ w₀ c₀)
  calc
    L' (act v) = L' v' := congrArg L' action
    _ = actualNormalizedSlotValue N p h' rfl (f s w₀) c₁ a₀ :=
      extendActualMiddleEnvelope_homogeneousCell F α hi N n p h' f a₀ w₀ c₁
    _ = actualNormalizedSlotValue N p h' η (f s w₀) c₁ a₀ :=
      actualNormalizedSlotValue_right_tensorWitness N p h' rfl η (f s w₀) c₀ a₀ x
    _ = J (actualNormalizedSlotValue N p h rfl (f s w₀) c₀ a₀) :=
      (actualNormalizedSlotValue_right N p h rfl (f s w₀) c₀ a₀ x).symm
    _ = J (L v) := congrArg J read.symm

#print axioms extendActualMiddleEnvelope_normalizedAtom_right
end HigherReconstruction.Characteristic.DiagonalBar
