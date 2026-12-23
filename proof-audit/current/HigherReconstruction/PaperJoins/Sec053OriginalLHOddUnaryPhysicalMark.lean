import HigherReconstruction.PaperJoins.Sec051OriginalPeifferLHTransfer
import HigherReconstruction.PaperJoins.Sec051NativeCOSWordActions

noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.MinimalIngress
open BarTriangular HHBarMap HHBarMap.DGSide HHPrimitive
open OriginalFullMixedPC
universe u
variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ] (W : HAdjoin.Data k Λ)

/-- Native representative, using the already elaborated `wordNeg` and the
public quotient calculation. No reduction of an untyped concatenation of
`identify`, `hMinusInWords` and `mkQ` in the declaration signature. -/
private theorem rawOddRead53 (z : W.cutModel.rawZ (-1)) :
    (wordNeg W z).val = W.words.π (W.out1 z.val) := by
  let q : W.cutModel.rawH (-1) :=
    Windows.OriginalMixedRawPC.rawQ (k:=k) (R:=W.Q) W.cutModel (-1) z
  let w : W.words.fragment.Hminus := W.hMinusInWords q
  let y : W.cutModel.odd := (W.cutModel.zMinus z).val
  have hn := cutKernel_natural W w
  have hc : W.cutHminus w = W.cutModel.hMinusCoord q := W.cutHminus.apply_symm_apply _
  have hcut : W.cutBalanced (wordNeg W z).val = W.cutModel.fragment.π y := calc
    _ = (cutKernel W (W.words.fragment.identify w)).val :=
      (cutKernel_apply W (W.words.fragment.identify w)).symm
    _ = (W.cutModel.fragment.identify (W.cutHminus w)).val :=
      congrArg (fun v : LinearMap.ker (cut W).bd => v.val) hn
    _ = (W.cutModel.fragment.identify (W.cutModel.hMinusCoord q)).val :=
      congrArg (fun v : W.cutModel.fragment.Hminus => (W.cutModel.fragment.identify v).val) hc
    _ = W.cutModel.fragment.π y :=
      Windows.OriginalMixedRawPC.rawKernelValue (k:=k) (T:=W.Q) W.cutModel z
  exact (W.cutBalanced.symm_apply_apply (wordNeg W z).val).symm.trans
    ((congrArg W.cutBalanced.symm hcut).trans (W.cutBalanced_inv y))

variable [Nontrivial W.words.fragment.H0]
    (F : Anchor.Local.Fibre (originalPeifferCoordinates51 W))

/-- On the actual marked odd class the unary component of the very same
strictly unital transfer reads b modulo original incoming boundaries. -/
theorem originalLHOddUnaryPhysicalMark53 (b : LinearMap.ker (balanced W).bd) :
    W.words.π (W.out1 ((basis W).ev (unary F.up.f
      (F.frame.mark.symm (DFinsupp.single (-1) (fullHminus W b)))))) = b.val := by
  let h := fullHminus W b
  let c := F.up.s (-1) h
  let e := Windows.cycles W.cutModel (Windows.signedInternal W) (-1)
  let z := e.symm c
  let v : W.cutModel.rawH (-1) :=
    Windows.OriginalMixedRawPC.rawQ (k:=k) (R:=W.Q) W.cutModel (-1) z
  have raw : Windows.raw W.cutModel (Windows.signedInternal W) (-1) v = h :=
    (Windows.raw_mk W.cutModel (Windows.signedInternal W) z).trans
      ((congrArg (At.boundaries (full W).W (full W).d (-1)).mkQ (e.apply_symm_apply c)).trans
        (F.up.mark (-1) h))
  have source : fullHminus W (wordNeg W z) =
      Windows.raw W.cutModel (Windows.signedInternal W) (-1) v := fullHminus_raw W v
  have mark : wordNeg W z = b := (fullHminus W).injective (source.trans raw)
  have u : (basis W).ev (unary F.up.f (F.frame.mark.symm (DFinsupp.single (-1) h))) = c.val :=
    fibreUpSectionValue51 F (-1) h
  exact (congrArg (fun a : W.Q => W.words.π (W.out1 a)) u).trans
    ((rawOddRead53 W z).symm.trans (congrArg (fun d : LinearMap.ker (balanced W).bd => d.val) mark))

#print axioms originalLHOddUnaryPhysicalMark53
end HigherReconstruction.PeifferBar.Adjoined.MinimalIngress
