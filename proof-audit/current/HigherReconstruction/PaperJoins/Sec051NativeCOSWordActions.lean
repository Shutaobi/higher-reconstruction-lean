import HigherReconstruction.PaperJoins.Sec051NativeCOSWordMarks

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section


namespace HigherReconstruction.PeifferBar.Windows.OriginalMixedRawPC
universe u
variable {k T : Type u} [Field k] [Ring T] [Algebra k T] (X : GoodDGCut.Model k T)

theorem rawKernelValue (z : X.rawZ (-1)) :
    (X.fragment.identify (X.hMinusCoord (rawQ X (-1) z))).val = X.fragment.π (X.zMinus z).val :=
  (congrArg (fun v : X.fragment.Hminus => (X.fragment.identify v).val) (X.hMinusCoord_mk z)).trans rfl

end HigherReconstruction.PeifferBar.Windows.OriginalMixedRawPC

namespace HigherReconstruction.PeifferBar.Adjoined.OriginalFullMixedPC
open HigherReconstruction.HHPrimitive HigherReconstruction.ActualMixedDescentPC
open PeifferLinear PeifferBridge TwoTerm
universe u
variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ] (W : HAdjoin.Data k Λ)

private theorem cutBalanced_L (a : Λ) (v : W.words.fragment.D) :
    W.cutBalanced ((balanced W).act.L a v) =
      (cut W).act.L (W.fromWords.even a) (W.cutBalanced v) := W.cutBalanced_left a v

private theorem cutBalanced_R (a : Λ) (v : W.words.fragment.D) :
    W.cutBalanced ((balanced W).act.R a v) =
      (cut W).act.R (W.fromWords.even a) (W.cutBalanced v) := W.cutBalanced_right a v

private theorem wordNeg_cut (z : W.cutModel.rawZ (-1)) :
    W.cutBalanced (wordNeg W z).val = W.cutModel.fragment.π (W.cutModel.zMinus z).val := by
  let q : W.cutModel.rawH (-1) :=
    Windows.OriginalMixedRawPC.rawQ (k:=k) (R:=W.Q) W.cutModel (-1) z
  let w : W.words.fragment.Hminus := W.hMinusInWords q
  have h := cutKernel_natural W w
  have hc : W.cutHminus w = W.cutModel.hMinusCoord q := W.cutHminus.apply_symm_apply _
  calc
    W.cutBalanced (wordNeg W z).val = (cutKernel W (W.words.fragment.identify w)).val :=
      (cutKernel_apply W (W.words.fragment.identify w)).symm
    _ = (W.cutModel.fragment.identify (W.cutHminus w)).val :=
      congrArg (fun v : LinearMap.ker (cut W).bd => v.val) h
    _ = (W.cutModel.fragment.identify (W.cutModel.hMinusCoord q)).val :=
      congrArg (fun v : W.cutModel.fragment.Hminus => (W.cutModel.fragment.identify v).val) hc
    _ = W.cutModel.fragment.π (W.cutModel.zMinus z).val :=
      Windows.OriginalMixedRawPC.rawKernelValue (k:=k) (T:=W.Q) W.cutModel z

theorem wordNeg_left_val (a : Λ) (z : W.cutModel.rawZ (-1)) :
    (wordNeg W (leftRaw W.cutModel (originalZero W a) z)).val =
      (balanced W).act.L a (wordNeg W z).val := by
  apply W.cutBalanced.injective
  rw [wordNeg_cut, cutBalanced_L, wordNeg_cut]
  change W.cutModel.fragment.π (W.cutModel.zMinus (leftRaw W.cutModel (originalZero W a) z)).val =
    W.cutModel.fragment.lbar (W.fromWords.even a) (W.cutModel.fragment.π (W.cutModel.zMinus z).val)
  rw [W.cutModel.fragment.lbar_π, actualFragment_left, originalZero, LinearEquiv.apply_symm_apply]

theorem wordNeg_right_val (a : Λ) (z : W.cutModel.rawZ (-1)) :
    (wordNeg W (rightRaw W.cutModel (originalZero W a) z)).val =
      (balanced W).act.R a (wordNeg W z).val := by
  apply W.cutBalanced.injective
  rw [wordNeg_cut, cutBalanced_R, wordNeg_cut]
  change W.cutModel.fragment.π (W.cutModel.zMinus (rightRaw W.cutModel (originalZero W a) z)).val =
    W.cutModel.fragment.rbar (W.fromWords.even a) (W.cutModel.fragment.π (W.cutModel.zMinus z).val)
  rw [W.cutModel.fragment.rbar_π, actualFragment_right, originalZero, LinearEquiv.apply_symm_apply]

def kernelL (a : Λ) (m : LinearMap.ker (balanced W).bd) : LinearMap.ker (balanced W).bd :=
  ⟨(balanced W).act.L a m.val, by
    change (balanced W).bd ((balanced W).act.L a m.val) = 0
    rw [(balanced W).left, show (balanced W).bd m.val=0 from m.property, mul_zero]⟩

def kernelR (a : Λ) (m : LinearMap.ker (balanced W).bd) : LinearMap.ker (balanced W).bd :=
  ⟨(balanced W).act.R a m.val, by
    change (balanced W).bd ((balanced W).act.R a m.val) = 0
    rw [(balanced W).right, show (balanced W).bd m.val=0 from m.property, zero_mul]⟩

theorem fullMarkedLeft_all (a : Λ) (m : LinearMap.ker (balanced W).bd) :
    cosLeft (full W) ((fullH0 W).symm (W.words.fragment.q a)) (fullHminus W m) =
      fullHminus W (kernelL W a m) := by
  obtain ⟨z,rfl⟩ := wordNeg_onto W m
  exact (markedLeft W a z).trans
    (congrArg (fullHminus W) (Subtype.ext (wordNeg_left_val W a z)))

theorem fullMarkedRight_all (a : Λ) (m : LinearMap.ker (balanced W).bd) :
    cosRight (full W) ((fullH0 W).symm (W.words.fragment.q a)) (fullHminus W m) =
      fullHminus W (kernelR W a m) := by
  obtain ⟨z,rfl⟩ := wordNeg_onto W m
  exact (markedRight W a z).trans
    (congrArg (fullHminus W) (Subtype.ext (wordNeg_right_val W a z)))

#print axioms fullMarkedLeft_all
#print axioms fullMarkedRight_all
end HigherReconstruction.PeifferBar.Adjoined.OriginalFullMixedPC
end
