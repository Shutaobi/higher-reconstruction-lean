import HigherReconstruction.HHBarCharBiActualHomogeneousUnitRead

/-! The left generator on a signed Finsupp atom changes its first
outside letter and contributes the sign of the original source degree
times the left letter degree. This concerns these atoms only. -/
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

private theorem leftTensorDegree {t d : ℤ} {T : Type*}
    (f : ∀ j : ℤ, t=j → T) (e : t=d) : f d e = f t rfl := by
  cases e
  rfl

theorem extendActualMiddleEnvelope_normalizedAtom_left (n : ℕ) (p : ℤ) {q u : ℤ}
    (f : ∀ j : ℤ, (actualMiddleComplex D n).X j →ₗ[k] (N.c ()).X (p+j))
    (a c : A) (w : List A) (hw : w.length=n)
    (e : (g a+1)+degree g w+(g c+1)=q) (y : B.c.X u) :
    let v : (actualTopLengthComplex D n).X q := e ▸ actualNormalizedAtomTopCell D n a c w hw
    extendActualMiddleEnvelope F N n p (q+u) f
        (actualTopEnvelopeAct F α hi n rfl (actualAbsoluteLeftSlot y) v) =
      N.act (X:=()) (Y:=()) (p+q) u (p+(q+u)) (by omega) (actualAbsoluteLeftSlot y)
        (extendActualMiddleEnvelope F N n p q f v) := by
  cases e
  let r := g a+1
  let s := degree g w
  let t := g c+1
  let q := r+s+t
  have h : s+t+r=q := by dsimp only [q]; omega
  have h' : s+t+(u+r)=q+u := by omega
  let a₀ : B.c.X r := actualFrameAtom F a
  let c₀ : B.c.X t := actualFrameAtom F c
  let a₁ : B.c.X (u+r) := B.m rfl y a₀
  let w₀ : (actualMiddleComplex D n).X s := actualMiddleWord D n w hw
  let z := frameActualMiddleAt D F.unit n s w₀
  let v := actualNormalizedAtomTopCell D n a c w hw
  let v' := actualHomogeneousSourceCell F α hi n h' a₁ w₀ c₀
  let R := actualAbsoluteLeftSlot (A:=B) y
  let T₀ := actualNormalizedSlotTensor (A:=B) (rfl : t+r=t+r) c₀ a₀
  let η : t+(u+r)=(t+r)+u := by omega
  let T₁ := actualNormalizedSlotTensor (A:=B) η c₀ a₁
  let act := actualTopEnvelopeAct F α hi n (rfl : q+u=q+u) R
  let old := actualTopEnvelopeAct F α hi n (show s+(t+r)=q by omega) T₀
  let more := actualTopEnvelopeAct F α hi n (show s+((t+r)+u)=q+u by omega)
  have ha : actualHomogeneousSourceCell F α hi n h a₀ w₀ c₀=v :=
    actualHomogeneousSourceCell_atoms F α hi n a c w hw
  have hv : v = twist (r*(s+t)) (old z) :=
    ha.symm.trans (actualHomogeneousSourceCell_twistRead F α hi n h a₀ w₀ c₀)
  have ha' : v' = twist ((u+r)*(s+t))
      (actualTopEnvelopeAct F α hi n (show s+(t+(u+r))=q+u by omega)
        (actualNormalizedSlotTensor rfl c₀ a₁) z) :=
    actualHomogeneousSourceCell_twistRead F α hi n h' a₁ w₀ c₀
  have hc : act (old z) = more ((enveloped α hi).m rfl T₀ R) z :=
    act_assoc (X:=()) (Y:=()) (Z:=()) (actualTopEnvelopeModule F α hi n)
      (by omega) rfl (by omega) z T₀ R
  have hm : (enveloped α hi).m rfl T₀ R = twist (r*u) T₁ :=
    actualNormalizedSlotTensor_mul_left α hi rfl rfl c₀ a₀ y
  have action : act v = twist (u*q) v' := by
    rw [hv,ha',twist_map act,hc,hm,twist_outer more,← twist_sum,← twist_sum]
    apply twist_same
    · rw [show u*q+(u+r)*(s+t)=r*(s+t)+r*u+2*(u*(s+t)) by rw [← h]; ring]
      omega
    · exact leftTensorDegree (t:=t+(u+r)) (fun j e =>
        actualTopEnvelopeAct F α hi n (show s+j=q+u by omega)
          (actualNormalizedSlotTensor e c₀ a₁) z) η
  let L := extendActualMiddleEnvelope F N n p q f
  let L' := extendActualMiddleEnvelope F N n p (q+u) f
  let J := N.act (X:=()) (Y:=()) (p+q) u (p+(q+u)) (by omega) R
  have read : L v = actualNormalizedSlotValue N p h rfl (f s w₀) c₀ a₀ :=
    (congrArg L ha.symm).trans
      (extendActualMiddleEnvelope_homogeneousCell F α hi N n p h f a₀ w₀ c₀)
  have read' : L' v' = actualNormalizedSlotValue N p h' η (f s w₀) c₀ a₁ :=
    (extendActualMiddleEnvelope_homogeneousCell F α hi N n p h' f a₁ w₀ c₀).trans
      (leftTensorDegree (t:=t+(u+r)) (fun _ e => actualNormalizedSlotValue N p h' e (f s w₀) c₀ a₁) η).symm
  calc
    L' (act v) = L' (twist (u*q) v') := congrArg L' action
    _ = twist (u*q) (L' v') := by rw [twist_map]
    _ = twist (u*q) (actualNormalizedSlotValue N p h' η (f s w₀) c₀ a₁) :=
      congrArg (DiagonalWeights.twist (u*q)) read'
    _ = J (actualNormalizedSlotValue N p h rfl (f s w₀) c₀ a₀) :=
      (actualNormalizedSlotValue_left N p h rfl (f s w₀) c₀ a₀ y).symm
    _ = J (L v) := congrArg J read.symm

#print axioms extendActualMiddleEnvelope_normalizedAtom_left
end HigherReconstruction.Characteristic.DiagonalBar
