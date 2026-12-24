import HigherReconstruction.HRFormsPointZero
import HigherReconstruction.HRFormsZeroCompare
import HigherReconstruction.HRFormsComposed

/-! Identify the actual all-dimensional Taylor map's action on the scalar
point. This uses the original positive-window scalar vector and its very
same Series.star, not an independent chosen simplicial vertex map. -/
set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.OddRoof.DiscChart
open scoped TensorProduct
variable {k I : Type} [Field k] [CharZero k] [DecidableEq I] [Fintype I]
variable {P : Palette k I} {W : ℕ} (o : Weight.Labels I)

def nativeSourceScalarZero31 (x : Weight.Pos k I W 1) :
    (polyOps k o W).Zero 0 :=
  (polyOps k o W).pointEquiv.symm (srcUnit x)

def nativeTargetScalarZero31 (P : Palette k I) (W : ℕ) (x : Pos P .even (W:ℤ) 1) :
    (hochOps P W).Zero 0 :=
  (hochOps P W).pointEquiv.symm (tgtUnit x)

set_option maxHeartbeats 1200000 in
theorem nativeOnFormsScalarZero31 (T : Series P W) (x : Weight.Pos k I W 1) :
    onForms o T (nativeSourceScalarZero31 o x) =
      nativeTargetScalarZero31 P W (vertexValue T x) := by
  apply (hochOps P W).pointEquiv.injective
  change pointGrade T (transport k o W 0 (nativeSourceScalarZero31 o x)) 0 =
    tgtUnit (vertexValue T x)
  let u := transport k o W 0 (nativeSourceScalarZero31 o x)
  have hu : u 0 = unitInput 0 x := rfl
  apply (pointForm_degree T 0 u).unique (pointGrade_read T u 0)
  apply Subtype.ext
  funext m
  rw [pointForm_zero T u x hu m]
  change (piece k 0 0).subtype.lTensor (Trunc P .even (W:ℤ) 1 m)
    ((layer P .even (W:ℤ) 1 m).mkQ (vertexValue T x) ⊗ₜ[k] unitForm k 0) =
    (layer P .even (W:ℤ) 1 m).mkQ (vertexValue T x) ⊗ₜ[k] (1 : Forms k 0)
  rw [LinearMap.lTensor_tmul]
  rfl

#print axioms nativeOnFormsScalarZero31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
