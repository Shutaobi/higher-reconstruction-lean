import HigherReconstruction.HR67VdBActualForwardReverseTensorWord
import HigherReconstruction.HR67VdBChosenFirstLetterEquiv
import HigherReconstruction.HR67VdBChosenFirstFrameActions

/-! The first-layer coordinates on the actual two chosen generator
spaces (and the same ℓz), not on a second copy with unproved endpoint
actions. The degree-minus-one corner decomposition is read in the
opposite order prescribed by the chosen dual frame. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords

open CompletedGinzburg CompletedQuotient
open scoped Classical

universe u
variable {k I X Y : Type u} [Field k] [Fintype I]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  (LX RX : (I → k) →ₐ[k] Module.End k X)
  (LY RY : (I → k) →ₐ[k] Module.End k Y)

def vdBActualReverseFrameFlip :
    (∀ i j : I, vdBChosenCorner LY RY i j) ≃ₗ[k]
      (∀ i j : I, VdBActualReverseCorners LY RY i j) where
  toFun z i j := z j i
  invFun z i j := z j i
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (commX : ∀ s t : I → k, Commute (LX s) (RX t))
  (commY : ∀ s t : I → k, Commute (LY s) (RY t))

def vdBActualGeneratorCornerEquiv :
    (X × (Y × (I → k))) ≃ₗ[k]
      VdBChosenGeneratorBlocks k (VdBActualForwardCorners LX RX) (VdBActualReverseCorners LY RY) :=
  LinearEquiv.prodCongr (vdBChosenCornerDecomp LX RX commX)
    (LinearEquiv.prodCongr ((vdBChosenCornerDecomp LY RY commY).trans (vdBActualReverseFrameFlip LY RY))
      (LinearEquiv.refl k (I → k)))

def vdBActualGeneratorBlockAction (s t : I → k) (x : X × (Y × (I → k))) :
    X × (Y × (I → k)) :=
  (LX s (RX t x.1), (LY s (RY t x.2.1), fun i => (s i * t i) * x.2.2 i))

theorem vdBActualGeneratorCornerEquiv_actions (s t : I → k) (x : X × (Y × (I → k))) :
    vdBActualGeneratorCornerEquiv LX RX LY RY commX commY (vdBActualGeneratorBlockAction LX RX LY RY s t x) =
      vdBChosenFirstFrameAction s t (vdBActualGeneratorCornerEquiv LX RX LY RY commX commY x) := by
  apply Prod.ext
  · funext i j
    change vdBChosenCornerCut LX RX i j (LX s (RX t x.1)) =
      (s i * t j) • vdBChosenCornerCut LX RX i j x.1
    exact vdBChosenCornerCut_actions_exact LX RX commX i j s t x.1
  · apply Prod.ext
    · funext i j
      change vdBChosenCornerCut LY RY j i (LY s (RY t x.2.1)) =
        (s j * t i) • vdBChosenCornerCut LY RY j i x.2.1
      exact vdBChosenCornerCut_actions_exact LY RY commY j i s t x.2.1
    · rfl

variable {B : I → I → Type u} [∀ i j, Finite (B i j)]
  (basis : ∀ i j, Module.Basis (B i j) k (VdBActualForwardCorners LX RX i j))
  (eta : ∀ i j, VdBActualReverseCorners LY RY i j ≃ₗ[k]
    (VdBActualForwardCorners LX RX i j →ₗ[k] k))

def vdBActualGeneratorFirstLetterEquiv :
    (X × (Y × (I → k))) ≃ₗ[k] (Letter I (VdBChosenArrowIndex B) → k) :=
  (vdBActualGeneratorCornerEquiv LX RX LY RY commX commY).trans (vdBChosenFirstLetterEquiv basis eta)

theorem vdBActualGeneratorFirstLetterEquiv_actions
    (s t : I → k) (x : X × (Y × (I → k))) (l : Letter I (VdBChosenArrowIndex B)) :
    let q := PCDual.GZ.gamma (vdBChosenQuiver B)
    vdBActualGeneratorFirstLetterEquiv LX RX LY RY commX commY basis eta
        (vdBActualGeneratorBlockAction LX RX LY RY s t x) l =
      (s (q.src l) * t (q.dst l)) * vdBActualGeneratorFirstLetterEquiv LX RX LY RY commX commY basis eta x l := by
  let q := PCDual.GZ.gamma (vdBChosenQuiver B)
  change vdBChosenFirstLetterArray basis eta
      (vdBActualGeneratorCornerEquiv LX RX LY RY commX commY (vdBActualGeneratorBlockAction LX RX LY RY s t x)) l =
    (s (q.src l) * t (q.dst l)) *
      vdBChosenFirstLetterArray basis eta (vdBActualGeneratorCornerEquiv LX RX LY RY commX commY x) l
  rw [vdBActualGeneratorCornerEquiv_actions]
  exact vdBChosenFirstLetterArray_both_actions basis eta s t
    (vdBActualGeneratorCornerEquiv LX RX LY RY commX commY x) l

#print axioms vdBActualGeneratorCornerEquiv_actions
#print axioms vdBActualGeneratorFirstLetterEquiv
#print axioms vdBActualGeneratorFirstLetterEquiv_actions
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
