import HigherReconstruction.PaperJoins.Sec025COSAllShapesTrueTensorDirectSumBoundary
import HigherReconstruction.PaperJoins.Sec025COSActualDGTargetSlotsTensor
import HigherReconstruction.PaperJoins.Sec025COSUnitDataFromSingleExternalBarMap

/-! Coordinates of ONE map between actual positive Hom tensor spaces.
R is not a map on native words, nor is a coalgebra, chain or quasi law
assumed here. For R = B∞(ρ) those laws belong to the same external ρ.
Fixed homogeneous slots are read at their shifted degree n-1. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable
open PointRecovery.Morita
open scoped Classical DirectSum
variable {A O : Type}

abbrev ActualCOSSourceLayoutSum21 (k : Type) [Field k] (H : Incidence A O) (g : A → ℤ) (i j : O) :=
  ⨁ d : ActualCOSPositiveShape21 j, ActualCOSLayoutTensor21 k H g i d

abbrev ActualCOSDGCellLayoutSum21 {k : Type} [Field k] (C : Category.{0,0,1} k) (X : O → C.Obj) (i j : O) :=
  ⨁ d : ActualCOSPositiveShape21 j,
    (actualOriginalGridCellTensor21 C X i d.val.1.1 d.val.1.2 d.val.2 : Type)

variable {k : Type} [Field k] {C : Category.{0,0,1} k} {X : O → C.Obj}

def actualCOSGenuineDGLayoutToPositive21 (D : Grid C X) (i j : O) :
    ActualCOSDGCellLayoutSum21 C X i j ≃ₗ[k] ActualPositiveHom21 k D.inc i j :=
  (DFinsupp.mapRange.linearEquiv (fun d : ActualCOSPositiveShape21 j =>
    actualGridCellsToOriginalTensor21 D i d.val.1.1 d.val.1.2 d.val.2)).trans
      (actualCOSAllShapeTensorPositive21 k D.inc D.g i j)

def actualCOSPhysicalRhoOfExternalLayoutTensors21 (H : Incidence A O) (g : A → ℤ) (D : Grid C X)
    (R : ∀ i j, ActualCOSSourceLayoutSum21 k H g i j →ₗ[k] ActualCOSDGCellLayoutSum21 C X i j) :
    PhysicalPositiveRho21 k H D.inc := fun i j =>
  (actualCOSGenuineDGLayoutToPositive21 D i j).toLinearMap.comp
    ((R i j).comp (actualCOSAllShapeTensorPositive21 k H g i j).symm.toLinearMap)

theorem actualCOSPhysicalRho_realLayoutSquare21 (H : Incidence A O) (g : A → ℤ) (D : Grid C X)
    (R : ∀ i j, ActualCOSSourceLayoutSum21 k H g i j →ₗ[k] ActualCOSDGCellLayoutSum21 C X i j) (i j : O) :
    (actualCOSPhysicalRhoOfExternalLayoutTensors21 H g D R i j).comp
      (actualCOSAllShapeTensorPositive21 k H g i j).toLinearMap =
      (actualCOSGenuineDGLayoutToPositive21 D i j).toLinearMap.comp (R i j) := by
  apply LinearMap.ext
  intro v
  let E := actualCOSAllShapeTensorPositive21 k H g i j
  exact congrArg (fun y : ActualCOSSourceLayoutSum21 k H g i j =>
    actualCOSGenuineDGLayoutToPositive21 D i j (R i j y)) (E.symm_apply_apply v)

/-- All output lengths, all target object sequences and degrees, on an
arbitrary (not necessarily basis) input. The right side uses the very
same genuine dg target cell tensors returned by R, not a zero complex. -/
theorem actualCOSPhysicalRho_trueTargetCoefficient21 (H : Incidence A O) (g : A → ℤ) (D : Grid C X)
    (R : ∀ i j, ActualCOSSourceLayoutSum21 k H g i j →ₗ[k] ActualCOSDGCellLayoutSum21 C X i j)
    (i j : O) (v : ActualCOSSourceLayoutSum21 k H g i j) (d : ActualCOSPositiveShape21 j)
    (z : physicalChainTuple21 D.inc D.g i d.val.1.1 d.val.1.2 d.val.2) :
    actualCOSPhysicalRhoOfExternalLayoutTensors21 H g D R i j (actualCOSAllShapeTensorPositive21 k H g i j v)
      (actualCOSIndexedTensorBasisEquiv21 D.inc D.g i j ⟨d,z⟩) =
      physicalChainBasis21 k D.inc D.g i d.val.1.1 d.val.1.2 d.val.2
        (actualGridCellsToOriginalTensor21 D i d.val.1.1 d.val.1.2 d.val.2 ((R i j v) d)) z := by
  have sq := LinearMap.congr_fun (actualCOSPhysicalRho_realLayoutSquare21 H g D R i j) v
  change actualCOSPhysicalRhoOfExternalLayoutTensors21 H g D R i j
    (actualCOSAllShapeTensorPositive21 k H g i j v) = actualCOSGenuineDGLayoutToPositive21 D i j (R i j v) at sq
  rw [sq]
  let G := DFinsupp.mapRange.linearEquiv (fun e : ActualCOSPositiveShape21 j =>
    actualGridCellsToOriginalTensor21 D i e.val.1.1 e.val.1.2 e.val.2)
  exact actualCOSAllShapeTensor_coefficient21 D.inc D.g i j (G (R i j v)) d z

#print axioms actualCOSPhysicalRho_realLayoutSquare21
#print axioms actualCOSPhysicalRho_trueTargetCoefficient21
end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable
end