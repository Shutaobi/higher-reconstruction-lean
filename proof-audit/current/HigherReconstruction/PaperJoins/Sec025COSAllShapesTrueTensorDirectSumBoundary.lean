import HigherReconstruction.PaperJoins.Sec025COSAllShapesGenuinePositivePathBasis
import HigherReconstruction.PaperJoins.Sec025COSTrueVertexCoproductTwoReads
import HigherReconstruction.PaperJoins.Sec025COSGenuinePositiveBarInsertionRead
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Data.Finsupp.ToDFinsupp

/-! Actual tensors, not only their indexing set: the positive vertex-to-
vertex bar is an algebraic direct sum of the genuine Hom tensor shapes. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable
open Characteristic.Unfold BarTriangular BarVariation BarCoderivation BarMarked
open scoped Classical TensorProduct DirectSum
variable {A O : Type}

abbrev ActualCOSLayoutTensor21 (k : Type) [Field k] (H : Incidence A O) (g : A → ℤ)
    (i : O) {j : O} (d : ActualCOSPositiveShape21 j) :=
  (physicalSourceTensor21 k H g i d.val.1.1 d.val.1.2 d.val.2 : Type)

def actualCOSAllShapeTensorPositive21 (k : Type) [Field k] (H : Incidence A O) (g : A → ℤ) (i j : O) :
    (⨁ d : ActualCOSPositiveShape21 j, ActualCOSLayoutTensor21 k H g i d) ≃ₗ[k]
      ActualPositiveHom21 k H i j :=
  (DFinsupp.mapRange.linearEquiv (fun d : ActualCOSPositiveShape21 j =>
    physicalChainBasis21 k H g i d.val.1.1 d.val.1.2 d.val.2)).trans
  ((_root_.sigmaFinsuppLequivDFinsupp (η := fun d : ActualCOSPositiveShape21 j =>
    physicalChainTuple21 H g i d.val.1.1 d.val.1.2 d.val.2) (N:=k) k).symm.trans
    (Finsupp.mapDomain.linearEquiv k k (actualCOSIndexedTensorBasisEquiv21 H g i j)))

variable {k : Type} [Field k] (H : Incidence A O) (g : A → ℤ) (i j : O)

/-- No collision of components: any genuine shape and any of its
tuples read one and only one coefficient of the original colored path. -/
theorem actualCOSAllShapeTensor_coefficient21
    (x : ⨁ d : ActualCOSPositiveShape21 j, ActualCOSLayoutTensor21 k H g i d)
    (d : ActualCOSPositiveShape21 j) (z : physicalChainTuple21 H g i d.val.1.1 d.val.1.2 d.val.2) :
    actualCOSAllShapeTensorPositive21 k H g i j x (actualCOSIndexedTensorBasisEquiv21 H g i j ⟨d,z⟩) =
      physicalChainBasis21 k H g i d.val.1.1 d.val.1.2 d.val.2 (x d) z := by
  let e := actualCOSIndexedTensorBasisEquiv21 H g i j
  change Finsupp.mapDomain e _ (e ⟨d,z⟩) = _
  exact Finsupp.mapDomain_apply e.injective _ ⟨d,z⟩

theorem actualCOSAllShapeTensor_lofRead21 (d : ActualCOSPositiveShape21 j)
    (v : ActualCOSLayoutTensor21 k H g i d)
    (z : physicalChainTuple21 H g i d.val.1.1 d.val.1.2 d.val.2) :
    actualCOSAllShapeTensorPositive21 k H g i j (DirectSum.lof k _ _ d v)
      (actualCOSIndexedTensorBasisEquiv21 H g i j ⟨d,z⟩) =
      physicalChainBasis21 k H g i d.val.1.1 d.val.1.2 d.val.2 v z := by
  rw [actualCOSAllShapeTensor_coefficient21,DirectSum.lof_apply]

/-- For an actual tensor product in a fixed shape, the coordinate is
the head-label coefficient times the tail coefficient, in that order.
This iterates down to the original one-slot Hom coordinate. -/
theorem actualCOSAllShapeTensor_tmul21 (t b : O) (p q : ℤ) (s : List (O×ℤ))
    (hj : physicalChainEnd21 b s = j)
    (x : (zeroCode k (labels H g i t)).X p) (y : (physicalSourceTensor21 k H g t b q s : Type))
    (a : PhysicalSourceSlot21 H g i t p) (z : physicalChainTuple21 H g t b q s) :
    let d : ActualCOSPositiveShape21 j := ⟨((t,p),(b,q)::s),hj⟩
    actualCOSAllShapeTensorPositive21 k H g i j (DirectSum.lof k _ _ d (x ⊗ₜ[k] y))
      (actualCOSIndexedTensorBasisEquiv21 H g i j ⟨d,(a,z)⟩) =
      originalCOSHomCoordinates21 k H g i t p x a * physicalChainBasis21 k H g t b q s y z := by
  dsimp only
  rw [actualCOSAllShapeTensor_lofRead21]
  change (_root_.finsuppTensorFinsupp' k _ _ ((TensorProduct.congr _ _) (x ⊗ₜ[k] y))) (a,z) = _
  rw [TensorProduct.congr_tmul,_root_.finsuppTensorFinsupp'_apply_apply]

theorem actualCOSAllShapeTensor_inverseRead21 (x : ActualPositiveHom21 k H i j)
    (d : ActualCOSPositiveShape21 j) (z : physicalChainTuple21 H g i d.val.1.1 d.val.1.2 d.val.2) :
    physicalChainBasis21 k H g i d.val.1.1 d.val.1.2 d.val.2
      (((actualCOSAllShapeTensorPositive21 k H g i j).symm x) d) z =
    x (actualCOSIndexedTensorBasisEquiv21 H g i j ⟨d,z⟩) := by
  let E := actualCOSAllShapeTensorPositive21 k H g i j
  exact (actualCOSAllShapeTensor_coefficient21 H g i j (E.symm x) d z).symm.trans
    (congrArg (fun y : ActualPositiveHom21 k H i j =>
      y (actualCOSIndexedTensorBasisEquiv21 H g i j ⟨d,z⟩)) (E.apply_symm_apply x))

/-- The inverse applied to the actual signed boundary reads the precise
native bar coefficient in the indicated receiving tensor layout. The
word inside insertionBar is the original source word; no conjugated or
assumed differential appears in the conclusion. -/
theorem actualCOSAllShapeTensor_inverseNativeBoundary21 {u : O → A} {m : Ops k A}
    (W : Objectwise H g u m) (a : OriginalPositivePath21 H i j) (d : ActualCOSPositiveShape21 j)
    (z : physicalChainTuple21 H g i d.val.1.1 d.val.1.2 d.val.2) :
    physicalChainBasis21 k H g i d.val.1.1 d.val.1.2 d.val.2
      (((actualCOSAllShapeTensorPositive21 k H g i j).symm
        (actualPositiveSignedBar21 H g m i j (Finsupp.single a 1))) d) z =
    insertionBar g (-m) (word a.val) (FreeMonoid.ofList (physicalChainWord21 H g i d.val.1.1 d.val.1.2 d.val.2 z)) := by
  let b := actualPositiveSignedBar21 H g m i j (Finsupp.single a 1)
  let v := actualCOSIndexedTensorBasisEquiv21 H g i j ⟨d,z⟩
  let key : OriginalPositivePath21 H i j → FreeMonoid A := fun w => FreeMonoid.ofList w.val
  have inj : Function.Injective key := fun x y h => Subtype.ext (congrArg FreeMonoid.toList h)
  have atKey : originalPositiveIntoWords21 k H i j b (key v) = b v := by
    change Finsupp.mapDomain key b (key v) = b v
    exact Finsupp.mapDomain_apply inj b v
  have native : originalPositiveIntoWords21 k H i j b = insertionBar g (-m) (word a.val) := by
    apply actualPositiveSignedBar_read21
    exact W.typed
  exact (actualCOSAllShapeTensor_inverseRead21 H g i j b d z).trans
    (atKey.symm.trans (congrArg (fun x : Words k A => x (key v)) native))

#print axioms actualCOSAllShapeTensorPositive21
#print axioms actualCOSAllShapeTensor_tmul21
#print axioms actualCOSAllShapeTensor_inverseNativeBoundary21
end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable
end