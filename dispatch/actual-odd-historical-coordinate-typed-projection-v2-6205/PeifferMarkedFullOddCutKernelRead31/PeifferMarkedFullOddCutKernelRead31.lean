import HigherReconstruction.PeifferFullBoth

/-! The old comparison on its actual cut representative, in the original
word coordinates. No replacement of either the cut or the full quotient. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined
universe u

section RawCut

variable {k T : Type u} [Field k] [Ring T] [Algebra k T]
  (X : GoodDGCut.Model k T)

/-- Pin the actual quotient map at an abstract cut before substituting
the original, instance-heavy adjoined cut. -/
def markedFullOddCutClass31 (x : X.rawZ (-1)) : X.rawH (-1) :=
  (X.win.Bd (-1)).mkQ x

theorem markedFullOddCutClass_surjective31 :
    Function.Surjective (markedFullOddCutClass31 X) :=
  Submodule.mkQ_surjective _

theorem markedFullOddCutClass_kernel31 (x : X.rawZ (-1)) :
    (X.kernelCoord (markedFullOddCutClass31 X x)).val =
      X.fragment.π (X.zMinus x).val :=
  X.kernelCoord_mk x

end RawCut

variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
  (W : HAdjoin.Data k Λ)

theorem markedFullOddCutKernelRead31 (x : W.cutModel.rawZ (-1)) :
    (W.words.fragment.identify
      (W.hMinusInWords (markedFullOddCutClass31 W.cutModel x))).val =
        W.words.fragment.π (W.out1 x.val) := by
  let q : W.cutModel.rawH (-1) := markedFullOddCutClass31 W.cutModel x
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
    have hn : n.val = W.cutModel.fragment.π w := markedFullOddCutClass_kernel31 W.cutModel x
    exact (cutKernel_apply W m).symm.trans
      ((congrArg (fun z : LinearMap.ker (cut W).bd => z.val) hk).trans hn)
  change m.val = W.words.fragment.π (W.out1 w.val)
  calc
    m.val = W.cutBalanced.symm (W.cutBalanced m.val) :=
      (W.cutBalanced.symm_apply_apply m.val).symm
    _ = W.cutBalanced.symm (W.cutModel.fragment.π w) :=
      congrArg (fun z : W.cutModel.fragment.D => W.cutBalanced.symm z) hv
    _ = _ := W.cutBalanced_inv w

#print axioms markedFullOddCutClass_surjective31
#print axioms markedFullOddCutClass_kernel31
#print axioms markedFullOddCutKernelRead31
end HigherReconstruction.PeifferBar.Adjoined
