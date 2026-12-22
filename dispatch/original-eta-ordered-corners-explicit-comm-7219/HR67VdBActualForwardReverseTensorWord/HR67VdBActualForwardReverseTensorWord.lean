import HigherReconstruction.HR67VdBChosenCornerCutActions
import HigherReconstruction.HR67VdBChosenLengthTwoProduct
import HigherReconstruction.HR67VdBActualMatchedMiddleRead
import HigherReconstruction.HR67VdBOrderedLengthTwoCorners

/-! Read one authentic ordered length-two Ginzburg word from the
same generator spaces: forward i→m followed by the reverse of j→m.
The matched middle tensor test and the native coefficient are the
same scalar, even on the explicit finite ordered corner expansion.
There is no chosen completed weak map and no differential assertion. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords

open CompletedGinzburg CompletedQuotient Literal
open scoped Classical BigOperators TensorProduct

universe u
variable {k I X Y : Type u} [Field k]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  (LX RX : (I → k) →ₐ[k] Module.End k X)
  (LY RY : (I → k) →ₐ[k] Module.End k Y)

abbrev VdBActualForwardCorners (i j : I) := ↥(vdBChosenCorner LX RX i j)
abbrev VdBActualReverseCorners (i j : I) := ↥(vdBChosenCorner LY RY j i)

def vdBActualForwardBlocks (x : X) :
    VdBChosenGeneratorBlocks k (VdBActualForwardCorners LX RX) (VdBActualReverseCorners LY RY) :=
  ((fun i j => vdBChosenCornerCut LX RX i j x), 0)

def vdBActualReverseBlocks (y : Y) :
    VdBChosenGeneratorBlocks k (VdBActualForwardCorners LX RX) (VdBActualReverseCorners LY RY) :=
  (0, ((fun i j => vdBChosenCornerCut LY RY j i y), 0))

variable {B : I → I → Type u}
  (basis : ∀ i j, Module.Basis (B i j) k (VdBActualForwardCorners LX RX i j))
  (eta : ∀ i j, VdBActualReverseCorners LY RY i j ≃ₗ[k]
    (VdBActualForwardCorners LX RX i j →ₗ[k] k))

def vdBActualForwardLetterTest (i m : I) (a : B i m) : X →ₗ[k] k :=
  ((basis i m).coord a).comp (vdBChosenCornerCut LX RX i m)

def vdBActualReverseLetterTest (j m : I) (b : B j m) : Y →ₗ[k] k :=
  let ev : (VdBActualForwardCorners LX RX j m →ₗ[k] k) →ₗ[k] k :=
    ⟨⟨fun p => p (basis j m b), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  ev.comp ((eta j m).toLinearMap.comp (vdBChosenCornerCut LY RY m j))

def vdBActualForwardReverseWord (i m j : I) (a : B i m) (b : B j m) :
    (PCDual.GZ.gamma (vdBChosenQuiver B)).Path :=
  (originalLengthTwoPrefix (PCDual.GZ.gamma (vdBChosenQuiver B))
    (PCDual.GZ.original ⟨i,m,a⟩) (PCDual.GZ.reverse ⟨j,m,b⟩) rfl).val

variable (commX : ∀ s t : I → k, Commute (LX s) (RX t))
  (commY : ∀ s t : I → k, Commute (LY s) (RY t))

include commX commY

theorem vdBActualForwardReverseWord_tensorRead
    (x : X) (y : Y) (i m j : I) (a : B i m) (b : B j m) :
    letI := vdBSplitActionModule RX
    letI := vdBSplitActionModule LY
    vdBActualMatchedMiddleRead RX LY m (vdBActualForwardLetterTest LX RX basis i m a)
        (vdBActualReverseLetterTest LX RX LY RY basis eta j m b) (x ⊗ₜ[I → k] y) =
      Literal.prod
        (vdBChosenNativeGeneratorMap basis eta (vdBActualForwardBlocks LX RX LY RY x))
        (vdBChosenNativeGeneratorMap basis eta (vdBActualReverseBlocks LX RX LY RY y))
        (vdBActualForwardReverseWord i m j a b) := by
  letI : Module (I → k) X := vdBSplitActionModule RX
  letI : Module (I → k) Y := vdBSplitActionModule LY
  rw [vdBActualMatchedMiddleRead_tmul, vdBActualForwardReverseWord,
    vdBChosenNativeProduct_forward_reverse]
  change (basis i m).coord a (vdBChosenCornerCut LX RX i m (RX (vdBSplitVertex k m) x)) *
      eta j m (vdBChosenCornerCut LY RY m j (LY (vdBSplitVertex k m) y)) (basis j m b) =
    (basis i m).repr (vdBChosenCornerCut LX RX i m x) a *
      eta j m (vdBChosenCornerCut LY RY m j y) (basis j m b)
  rw [vdBChosenCornerCut_rightMark LX RX commX, vdBChosenCornerCut_leftMark LY RY commY,
    Module.Basis.coord_apply]

theorem vdBActualForwardReverseWord_orderedSum [Fintype I]
    (x : X) (y : Y) (i m j : I) (a : B i m) (b : B j m) :
    letI := vdBSplitActionModule RX
    letI := vdBSplitActionModule LY
    vdBActualMatchedMiddleRead RX LY m (vdBActualForwardLetterTest LX RX basis i m a)
        (vdBActualReverseLetterTest LX RX LY RY basis eta j m b)
        (∑ s : I, ∑ t : I, ∑ u : I,
          vdBCornerProjection LX RX s t x ⊗ₜ[I → k] vdBCornerProjection LY RY t u y) =
      Literal.prod
        (vdBChosenNativeGeneratorMap basis eta (vdBActualForwardBlocks LX RX LY RY x))
        (vdBChosenNativeGeneratorMap basis eta (vdBActualReverseBlocks LX RX LY RY y))
        (vdBActualForwardReverseWord i m j a b) := by
  letI : Module (I → k) X := vdBSplitActionModule RX
  letI : Module (I → k) Y := vdBSplitActionModule LY
  rw [← vdBActualCornerTensor_orderedSum LX RX LY RY commX x y]
  exact vdBActualForwardReverseWord_tensorRead LX RX LY RY basis eta commX commY x y i m j a b

#print axioms vdBActualForwardReverseWord_tensorRead
#print axioms vdBActualForwardReverseWord_orderedSum
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
