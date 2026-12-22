import HigherReconstruction.HR67VdBSameChosenPhiSourceSigma
import HigherReconstruction.HR67VdBSameChosenPhiSourceEtaMoment
import HigherReconstruction.HR67VdBNativeTimeBlockSigmaDifferential

/-! Only the forward transport of the time law of the *one chosen*
source of Van den Bergh 11.2.1(2d), in the split trace-one convention.
This does not construct the source, the CY class, η, or d_T. -/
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
local notation "Fam" => VdBSameChosenPhiProduct LX RX LY RY commX commY basis eta
local notation "sigmaT" => vdBSameChosenSourceSigmaContraction LX RX LY RY commX commY basis eta
local notation "etaT" => vdBSameChosenSourceEtaMoment LX RX LY RY commX commY basis eta

local instance : AddCommGroup Fam :=
  vdBSameChosenPhiProductAdd LX RX LY RY commX commY basis eta

/-- Forward consumer of the exact equation on the selected completed
source, with all terms obtained from the same opposite η-dual frame. -/
theorem vdBSameChosenPhi_originalTotalTimeFromSource [Fintype (VdBChosenArrowIndex B)]
    (dT : Fam →+ Fam)
    (htime : dT (gen ((0 : X), ((0 : Y), (1 : I → k)))) =
      sigmaT (etaT Finset.univ)) :
    Φ (dT (gen ((0 : X), ((0 : Y), (1 : I → k))))) =
      Literal.originalUncutMoment (k:=k) (vdBChosenQuiver B) Finset.univ := by
  let s : Finset (VdBChosenArrowIndex B) := Finset.univ
  let m := vdBChosenEtaTotalMoment basis eta s
  let read : ((Γv).Path → k) → ((Γv).Path → k) :=
    fun f => vdBOriginalNativeSigmaAction Γv f (vdBOriginalSplitSigma (k:=k) (I:=I))
  calc
    _ = read (Φ (etaT s)) :=
      vdBSameChosenPhi_sourceTimeFromSigma LX RX LY RY commX commY basis eta dT (etaT s) htime
    _ = read m := congrArg read
      (vdBSameChosenPhi_sourceEtaMoment LX RX LY RY commX commY basis eta s)
    _ = m := vdBChosenEtaTotalMoment_sigma_fixed basis eta s
    _ = _ := vdBChosenEtaTotalMoment_isOriginal basis eta s

#print axioms vdBSameChosenPhi_originalTotalTimeFromSource
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
