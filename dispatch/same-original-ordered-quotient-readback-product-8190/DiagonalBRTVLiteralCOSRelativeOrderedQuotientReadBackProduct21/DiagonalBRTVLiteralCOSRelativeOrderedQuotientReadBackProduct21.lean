import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeOrderedQuotientReadBack21
import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeOrderedQuotientMul21

/-! Composition of two actual ordered quotient classes under the
existing read-back agrees with multiplication in the same original
relative μ-quotient. Representatives are taken through the two native
mkQ maps. This is not injectivity of the read-back. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (K : Type) [Field K]

theorem relativeCOSOrderedQuotientReadBack_mul21
    (i j r : Slot.{0}) (n m : ℤ)
    (x : RelativeCOSOrderedWordQuotient21 S K i j n)
    (y : RelativeCOSOrderedWordQuotient21 S K j r m) :
    (relativeCOSOrderedQuotientReadBack21 S K i r (n+m)
        (relativeCOSOrderedQuotientMul21 S K i j r n m x y)).val =
      (relativeCOSOrderedQuotientReadBack21 S K i j n x).val *
        (relativeCOSOrderedQuotientReadBack21 S K j r m y).val := by
  obtain ⟨a,rfl⟩ := Submodule.mkQ_surjective (relativeCOSOrderedKernelSpan21 S K i j n) x
  obtain ⟨b,rfl⟩ := Submodule.mkQ_surjective (relativeCOSOrderedKernelSpan21 S K j r m) y
  simp only [relativeCOSOrderedQuotientMul_mk_mk21, relativeCOSOrderedQuotientReadBack_mk21]
  exact relativeOrderedPositiveWordCoeff_mul21 S K i j r n m a b

#print axioms relativeCOSOrderedQuotientReadBack_mul21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
