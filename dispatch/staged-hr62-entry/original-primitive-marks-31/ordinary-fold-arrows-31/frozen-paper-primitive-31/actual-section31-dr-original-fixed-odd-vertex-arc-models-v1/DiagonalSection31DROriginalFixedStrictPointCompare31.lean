import HigherReconstruction.DiagonalSection31DROriginalHochSidePointModel31
import HigherReconstruction.DiagonalSection31DROriginalHochEvenPointEquiv31

/-! The two actual strict arrows on zero simplices are the original
linear maps straight D under the given point identifications. The even
target here is the already verified point equivalence, not a duplicate. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex

open HigherReconstruction.HRForms
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open scoped TensorProduct

variable {k I : Type} [Field k] [Fintype I] [DecidableEq I] [CharZero k]

theorem originalFixedToOddMCMap_point31 (P : Palette k I) (W : ℕ)
    (u : DR.Vert P .fixed (W:ℤ)) :
    (originalFixedToOddMCMap31 P W).app 0 (originalHochSidePointEquiv31 P .fixed W u) =
      originalHochSidePointEquiv31 P .odd W (DR.straight (inclusion_DR P (W:ℤ)) u) := by
  let A := originalHochSideOps31 P .odd W
  let v := DR.straight (inclusion_DR P (W:ℤ)) u
  let x := originalHochSidePointEquiv31 P .fixed W u
  apply Subtype.ext
  apply A.pointEquiv.injective
  apply Subtype.ext
  funext m
  change ((((originalFixedToOddMCMap31 P W).app 0 x).val 0).val m) =
    (((originalHochSidePointEquiv31 P .odd W v).val 0).val m)
  rw [originalFixedToOddMCMap_at31, originalHochSidePoint_at31, originalHochSidePoint_at31,
    LinearMap.rTensor_tmul]
  have h := IntervalQuotient.fixedToOddTrunc_cut31 P (W:ℤ) 1 m (DR.Hochschild.initial u)
  exact congrArg (fun z : Trunc P .odd (W:ℤ) 1 m => z ⊗ₜ[k] unitForm k 0) h

theorem originalFixedToEvenMCMap_point31 (P : Palette k I) (W : ℕ)
    (u : DR.Vert P .fixed (W:ℤ)) :
    (originalFixedToEvenMCMap31 P W).app 0 (originalHochSidePointEquiv31 P .fixed W u) =
      nativeHochEvenPointEquiv31 P W (DR.straight (literal_DR P (W:ℤ)) u) := by
  let A := hochOps P W
  let v := DR.straight (literal_DR P (W:ℤ)) u
  let x := originalHochSidePointEquiv31 P .fixed W u
  apply Subtype.ext
  apply A.pointEquiv.injective
  apply Subtype.ext
  funext m
  change ((((originalFixedToEvenMCMap31 P W).app 0 x).val 0).val m) =
    (((nativeHochEvenPointEquiv31 P W v).val 0).val m)
  have hv : (((nativeHochEvenPointEquiv31 P W v).val 0).val m) =
      IntervalQuotient.cut P .even (W:ℤ) 1 m (DR.Hochschild.initial v) ⊗ₜ[k] unitForm k 0 :=
    congrArg (fun z : A.Zero 0 => (z 0).val m) (nativeHochEvenPointEquiv_val31 P W v)
  rw [originalFixedToEvenMCMap_at31, originalHochSidePoint_at31, LinearMap.rTensor_tmul, hv]
  have h := IntervalQuotient.fixedToEvenTrunc_cut31 P (W:ℤ) 1 m (DR.Hochschild.initial u)
  exact congrArg (fun z : Trunc P .even (W:ℤ) 1 m => z ⊗ₜ[k] unitForm k 0) h

#print axioms originalFixedToOddMCMap_point31
#print axioms originalFixedToEvenMCMap_point31

end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
