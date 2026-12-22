import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeOrderedQuotientMulFaces21

/-! The first right quotient lift is linear in the actual remaining
left factor, and kills its explicit ordered relation span. Test this
only on representatives of the same right quotient. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (K : Type) [Field K]

def relativeCOSOrderedQuotientRightFamily21 (i j r : Slot.{0}) (n m : ℤ) :
    relativeOrderedPositiveWordSupport21 S K i j n →ₗ[K]
      ((↥(relativeOrderedPositiveWordSupport21 S K j r m) ⧸ relativeCOSOrderedKernelSpan21 S K j r m) →ₗ[K]
        (↥(relativeOrderedPositiveWordSupport21 S K i r (n+m)) ⧸ relativeCOSOrderedKernelSpan21 S K i r (n+m))) where
  toFun := relativeCOSOrderedQuotientRight21 S K i j r n m
  map_add' x x' := by
    apply LinearMap.ext
    intro z
    obtain ⟨y,rfl⟩ := Submodule.mkQ_surjective (relativeCOSOrderedKernelSpan21 S K j r m) z
    simp only [LinearMap.add_apply, relativeCOSOrderedQuotientRight_mk21]
    let R := relativeCOSOrderedWordRightMulLinear21 S K i j r n m y
    let Q := relativeCOSOrderedKernelSpan21 S K i r (n+m)
    change Q.mkQ (R (x+x')) = Q.mkQ (R x) + Q.mkQ (R x')
    simp only [map_add]
  map_smul' a x := by
    apply LinearMap.ext
    intro z
    obtain ⟨y,rfl⟩ := Submodule.mkQ_surjective (relativeCOSOrderedKernelSpan21 S K j r m) z
    simp only [LinearMap.smul_apply, relativeCOSOrderedQuotientRight_mk21]
    let R := relativeCOSOrderedWordRightMulLinear21 S K i j r n m y
    let Q := relativeCOSOrderedKernelSpan21 S K i r (n+m)
    change Q.mkQ (R (a • x)) = a • Q.mkQ (R x)
    simp only [map_smul]

theorem relativeCOSOrderedQuotientRightFamily_span_le_ker21
    (i j r : Slot.{0}) (n m : ℤ) :
    relativeCOSOrderedKernelSpan21 S K i j n ≤
      LinearMap.ker (relativeCOSOrderedQuotientRightFamily21 S K i j r n m) := by
  intro x hx
  apply LinearMap.mem_ker.mpr
  apply LinearMap.ext
  intro z
  obtain ⟨y,rfl⟩ := Submodule.mkQ_surjective (relativeCOSOrderedKernelSpan21 S K j r m) z
  change relativeCOSOrderedQuotientRight21 S K i j r n m x
    ((relativeCOSOrderedKernelSpan21 S K j r m).mkQ y) = 0
  rw [relativeCOSOrderedQuotientRight_mk21, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact relativeCOSOrderedKernelSpan_mulRight21 S K i j r n m hx y

#print axioms relativeCOSOrderedQuotientRightFamily21
#print axioms relativeCOSOrderedQuotientRightFamily_span_le_ker21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
