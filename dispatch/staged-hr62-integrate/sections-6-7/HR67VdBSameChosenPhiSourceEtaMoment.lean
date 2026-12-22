import HigherReconstruction.HR67VdBSameChosenPhiAdditiveTime
import HigherReconstruction.HR67VdBSameChosenPhiReverseAtom
import HigherReconstruction.HR67VdBChosenEtaCrossCornerMoment

/-! Read the word image of the same skew eta tensor, from the chosen
forward frame and its actual opposite eta-dual, on the same Φ.
This proves only the finite eta assembly and uses no d_T equation. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords

open CompletedGinzburg CompletedQuotient
open scoped Classical BigOperators

universe u
variable {k I X Y : Type u} [Field k] [Fintype I]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  {B : I → I → Type u} [∀ i j, Finite (B i j)]
  (LX RX : (I → k) →ₐ[k] Module.End k X) (LY RY : (I → k) →ₐ[k] Module.End k Y)
  (commX : ∀ s t : I → k, Commute (LX s) (RX t))
  (commY : ∀ s t : I → k, Commute (LY s) (RY t))
  (basis : ∀ i j, Module.Basis (B i j) k (VdBActualForwardCorners LX RX i j))
  (eta : ∀ i j, VdBActualReverseCorners LY RY i j ≃ₗ[k]
    (VdBActualForwardCorners LX RX i j →ₗ[k] k))

local notation "Γv" => PCDual.GZ.gamma (vdBChosenQuiver B)
local notation "Φ" => vdBSameChosenLengthPhi LX RX LY RY commX commY basis eta
local notation "gen" => vdBSameChosenCompletedGenerator LX RX LY RY commX commY basis eta
local notation "conv" => vdBSameChosenLengthConvolution LX RX LY RY commX commY basis eta
local notation "Fam" => VdBSameChosenPhiProduct LX RX LY RY commX commY basis eta

local instance : AddCommGroup Fam :=
  vdBSameChosenPhiProductAdd LX RX LY RY commX commY basis eta

private def vdBSameChosenEtaSourceForward (a : VdBChosenArrowIndex B) : Fam :=
  gen ((vdBActualGeneratorCornerEquiv LX RX LY RY commX commY).symm
    (vdBChosenForwardGeneratorBlock basis a.1 a.2.1 a.2.2))

local notation "fwd" => vdBSameChosenEtaSourceForward LX RX LY RY commX commY basis eta
local notation "rev" => vdBSameChosenCompletedReverse LX RX LY RY commX commY basis eta

private theorem vdBSameChosenPhi_etaForward_read (a : VdBChosenArrowIndex B) :
    Φ (fwd a) = vdBChosenNativeGeneratorMap basis eta
      (vdBChosenForwardGeneratorBlock basis a.1 a.2.1 a.2.2) := by
  let C := vdBActualGeneratorCornerEquiv LX RX LY RY commX commY
  let z := vdBChosenForwardGeneratorBlock basis a.1 a.2.1 a.2.2
  calc
    _ = vdBNativeOneLetterInsert Γv
        (vdBActualGeneratorFirstLetterEquiv LX RX LY RY commX commY basis eta (C.symm z)) :=
      vdBSameChosenLengthPhi_generator LX RX LY RY commX commY basis eta (C.symm z)
    _ = _ := by
      change vdBChosenNativeGeneratorMap basis eta (C (C.symm z)) =
        vdBChosenNativeGeneratorMap basis eta z
      rw [C.apply_symm_apply]

/-- The two ordered source products of one chosen opposite pair. -/
def vdBSameChosenSourceEtaMomentTerm (a : VdBChosenArrowIndex B) : Fam :=
  let r : Fam := rev a.1 a.2.1 a.2.2
  conv (fwd a) r - conv r (fwd a)

local notation "term" => vdBSameChosenSourceEtaMomentTerm LX RX LY RY commX commY basis eta

theorem vdBSameChosenPhi_sourceEtaMomentTerm (a : VdBChosenArrowIndex B) :
    Φ (term a) = vdBChosenEtaMomentTerm basis eta a.1 a.2.1 a.2.2 := by
  let A := vdBSameChosenLengthPhiAddEquiv LX RX LY RY commX commY basis eta
  let f : Fam := fwd a
  let r : Fam := rev a.1 a.2.1 a.2.2
  let nf := vdBChosenNativeGeneratorMap basis eta (vdBChosenForwardGeneratorBlock basis a.1 a.2.1 a.2.2)
  let nr := vdBChosenNativeGeneratorMap basis eta (vdBChosenReverseGeneratorBlock basis eta a.1 a.2.1 a.2.2)
  have hf : Φ f = nf := vdBSameChosenPhi_etaForward_read LX RX LY RY commX commY basis eta a
  have hr : Φ r = nr :=
    (vdBSameChosenLengthPhi_reverse_atom LX RX LY RY commX commY basis eta a.1 a.2.1 a.2.2).trans
      (vdBChosenNativeReverseGenerator_atom basis eta a.1 a.2.1 a.2.2).symm
  have hm (x y : Fam) : Φ (conv x y) = Literal.prod (Φ x) (Φ y) := by
    funext p
    exact (vdBSameChosenPhi_convolution_coeff LX RX LY RY commX commY basis eta x y p).symm
  change A (conv f r - conv r f) = _
  rw [map_sub]
  change Φ (conv f r) - Φ (conv r f) = Literal.prod nf nr - Literal.prod nr nf
  rw [hm f r, hm r f, hf, hr]

def vdBSameChosenSourceEtaMoment (s : Finset (VdBChosenArrowIndex B)) : Fam :=
  ∑ a ∈ s, term a

theorem vdBSameChosenPhi_sourceEtaMoment (s : Finset (VdBChosenArrowIndex B)) :
    Φ (vdBSameChosenSourceEtaMoment LX RX LY RY commX commY basis eta s) =
      vdBChosenEtaTotalMoment basis eta s := by
  let A := vdBSameChosenLengthPhiAddEquiv LX RX LY RY commX commY basis eta
  change A (∑ a ∈ s, term a) = _
  rw [map_sum, vdBChosenEtaTotalMoment]
  exact Finset.sum_congr rfl
    (fun a _ => vdBSameChosenPhi_sourceEtaMomentTerm LX RX LY RY commX commY basis eta a)

#print axioms vdBSameChosenPhi_sourceEtaMomentTerm
#print axioms vdBSameChosenPhi_sourceEtaMoment
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
