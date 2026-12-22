import HigherReconstruction.HR67GZOriginalFirstLengthFactorization
import HigherReconstruction.HR67GZOriginalNativeEmptyCoordinate
import HigherReconstruction.HR67GZOriginalDoubleJunctionProduct

/-! The original degree-zero augmentation really reads the empty
coordinates on the full native product. At length one the only cuts
are empty/letter and letter/empty, with their original exterior marks.
No external comparison map or new algebra model is taken as input. -/

noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords

open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor
open Literal
open scoped Classical

universe u
variable {k I J : Type u} [Field k] (q : GradedQuiver I J)

/-- The actual augmentation factors through cohomological degree zero,
but reads only the empty path at each vertex. -/
theorem originalNativeZeroAugment_projection_read (x : q.Path → k) (i : I) :
    originalNativeZeroAugment (degreeProjection 0 x) i = x (originalNativeEmptyPath q i) := rfl

theorem originalNativeZeroAugment_projection_product (x y : q.Path → k) :
    originalNativeZeroAugment (degreeProjection 0 (prod x y)) =
      originalNativeZeroAugment (degreeProjection 0 x) *
        originalNativeZeroAugment (degreeProjection 0 y) := by
  funext i
  change originalNativeZeroAugment (degreeProjection 0 (prod x y)) i =
    originalNativeZeroAugment (degreeProjection 0 x) i *
      originalNativeZeroAugment (degreeProjection 0 y) i
  simp only [originalNativeZeroAugment_projection_read]
  change full q x i [] * full q y i [] =
    x (originalNativeEmptyPath q i) * y (originalNativeEmptyPath q i)
  have hi : q.Composable i [] := trivial
  simp only [full, dif_pos hi, originalNativeEmptyPath]

/-- Projection to each literal one-letter path in the original chart.
For the Ginzburg alphabet this retains its actual type of letter. -/
def originalNativeLengthOneProjection : (q.Path → k) →ₗ[k] (J → k) where
  toFun x a := x (originalLengthOneWord q a).val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem originalNativeLengthOneProjection_product (x y : q.Path → k) (a : J) :
    originalNativeLengthOneProjection q (prod x y) a =
      originalNativeZeroAugment (degreeProjection 0 x) (q.src a) *
          originalNativeLengthOneProjection q y a +
        originalNativeLengthOneProjection q x a *
          originalNativeZeroAugment (degreeProjection 0 y) (q.dst a) := by
  simp only [originalNativeZeroAugment_projection_read]
  change full q x (q.src a) [] * full q y (q.src a) [a] +
      full q x (q.src a) [a] * full q y (q.dst a) [] =
    x (originalNativeEmptyPath q (q.src a)) * y (originalLengthOneWord q a).val +
      x (originalLengthOneWord q a).val * y (originalNativeEmptyPath q (q.dst a))
  have hsrc : q.Composable (q.src a) [] := trivial
  have hdst : q.Composable (q.dst a) [] := trivial
  have ha : q.Composable (q.src a) [a] := ⟨rfl, trivial⟩
  simp only [full, dif_pos hsrc, dif_pos hdst, dif_pos ha,
    originalNativeEmptyPath, originalLengthOneWord]

#print axioms originalNativeZeroAugment_projection_read
#print axioms originalNativeZeroAugment_projection_product
#print axioms originalNativeLengthOneProjection_product
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
