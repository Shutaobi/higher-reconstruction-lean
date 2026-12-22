import HigherReconstruction.PeifferFullBoth

/-! The old comparison on its actual cut representative, in the original
word coordinates. No replacement of either the cut or the full quotient. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined
universe u

variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
  (W : HAdjoin.Data k Λ)

theorem markedFullOddCutKernelRead31 (x : W.cutModel.rawZ (-1)) :
    (W.words.fragment.identify
      (W.hMinusInWords ((W.cutModel.win.Bd (-1)).mkQ x))).val =
        W.words.fragment.π (W.out1 x.val) := by
  let q : W.cutModel.rawH (-1) := (W.cutModel.win.Bd (-1)).mkQ x
  let y : W.words.fragment.Hminus := W.hMinusInWords q
  let m : LinearMap.ker (balanced W).bd := W.words.fragment.identify y
  let n : LinearMap.ker (cut W).bd := W.cutModel.kernelCoord q
  have hk : cutKernel W m = n := by
    have h : W.cutHminus y = W.cutModel.hMinusCoord q :=
      W.cutHminus.apply_symm_apply _
    exact (cutKernel_natural W y).trans
      (congrArg (fun z : W.cutModel.fragment.Hminus => W.cutModel.fragment.identify z) h)
  let w : W.cutModel.odd := (W.cutModel.zMinus x).val
  have hv : W.cutBalanced m.val = W.cutModel.fragment.π w := by
    have hn : n.val = W.cutModel.fragment.π w := W.cutModel.kernelCoord_mk x
    exact (cutKernel_apply W m).symm.trans
      ((congrArg (fun z : LinearMap.ker (cut W).bd => z.val) hk).trans hn)
  change m.val = W.words.fragment.π (W.out1 w.val)
  calc
    m.val = W.cutBalanced.symm (W.cutBalanced m.val) :=
      (W.cutBalanced.symm_apply_apply m.val).symm
    _ = W.cutBalanced.symm (W.cutModel.fragment.π w) :=
      congrArg (fun z : W.cutModel.fragment.D => W.cutBalanced.symm z) hv
    _ = _ := W.cutBalanced_inv w

#print axioms markedFullOddCutKernelRead31
end HigherReconstruction.PeifferBar.Adjoined
