import HigherReconstruction.HR67VdBSameChosenPhiAdditiveTime
import HigherReconstruction.HR67VdBSameChosenPhiSourceScalar
import HigherReconstruction.HR67GZOriginalPrimitiveSigmaAction

/-! The same source separability contraction is carried forward by Φ.
Only the required source time equation is supplied by the chosen
normalized VdB dg witness. No target differential enters the proof. -/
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
local notation "ins₀" => vdBSameChosenSourceScalarInsert LX RX LY RY commX commY basis eta

local instance : AddCommGroup Fam :=
  vdBSameChosenPhiProductAdd LX RX LY RY commX commY basis eta

private theorem vdBSameChosenPhi_sigma_product (x y : Fam) :
    Φ (conv x y) = Literal.prod (Φ x) (Φ y) := by
  funext p
  exact (vdBSameChosenPhi_convolution_coeff LX RX LY RY commX commY basis eta x y p).symm

/-- Before taking coordinates, split Casimir contraction is a finite
sum of the two original exterior source actions. -/
def vdBSameChosenSourceSigmaContraction (x : Fam) : Fam :=
  ∑ i : I, conv (ins₀ (vdBSplitVertex k i)) (conv x (ins₀ (vdBSplitVertex k i)))

theorem vdBSameChosenPhi_sourceSigma (x : Fam) :
    Φ (vdBSameChosenSourceSigmaContraction LX RX LY RY commX commY basis eta x) =
      vdBOriginalNativeSigmaAction Γv (Φ x) (vdBOriginalSplitSigma (k:=k) (I:=I)) := by
  let A := vdBSameChosenLengthPhiAddEquiv LX RX LY RY commX commY basis eta
  change A (∑ i : I, conv (ins₀ (vdBSplitVertex k i)) (conv x (ins₀ (vdBSplitVertex k i)))) = _
  rw [map_sum, vdBOriginalNativeSigmaAction_sum]
  apply Finset.sum_congr rfl
  intro i _
  let e : Fam := ins₀ (vdBSplitVertex k i)
  have he : Φ e = Literal.atom (q:=Γv) i [] :=
    vdBSameChosenPhi_sourceScalar_mark LX RX LY RY commX commY basis eta i
  change Φ (conv e (conv x e)) = Literal.prod (Literal.atom (q:=Γv) i [])
    (Literal.prod (Φ x) (Literal.atom (q:=Γv) i []))
  rw [vdBSameChosenPhi_sigma_product LX RX LY RY commX commY basis eta e (conv x e),
    vdBSameChosenPhi_sigma_product LX RX LY RY commX commY basis eta x e, he]

/-- Forward use of the source time equation. Instantiate x with the
word image of the same source's skew tensor η, not its native target.
The manuscript's actual d_T must supply htime on the chosen z. -/
theorem vdBSameChosenPhi_sourceTimeFromSigma (dT : Fam →+ Fam) (x : Fam)
    (htime : dT (gen ((0 : X), ((0 : Y), (1 : I → k)))) =
      vdBSameChosenSourceSigmaContraction LX RX LY RY commX commY basis eta x) :
    Φ (dT (gen ((0 : X), ((0 : Y), (1 : I → k))))) =
      vdBOriginalNativeSigmaAction Γv (Φ x) (vdBOriginalSplitSigma (k:=k) (I:=I)) :=
  (congrArg (fun z : Fam => Φ z) htime).trans
    (vdBSameChosenPhi_sourceSigma LX RX LY RY commX commY basis eta x)

#print axioms vdBSameChosenPhi_sourceSigma
#print axioms vdBSameChosenPhi_sourceTimeFromSigma
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
