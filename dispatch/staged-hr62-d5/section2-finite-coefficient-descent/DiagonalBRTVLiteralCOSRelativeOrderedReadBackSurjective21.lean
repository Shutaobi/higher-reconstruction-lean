import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeOrderedEndpointDegreeWordRange21
import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeOrderedDegreeCornerSandwichSum21
import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeOrderedReadBackLeftInverse21

/-! Same fixed endpoint/degree range and the opposite composition
of the same ordinary Φ with its actual quotient detector. The
required finite homogeneous generation is derived from the raw
lift and per-word range argument, not prescribed as a premise. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (K : Type) [Field K]

theorem relativeCOSOrderedQuotientReadBack_surjective21 (i j : Slot.{0}) (n : ℤ) :
    Function.Surjective (relativeCOSOrderedQuotientReadBack21 S K i j n) := by
  intro z
  obtain ⟨x,_,hdegree,hsum⟩ := relativeCOSOrderedDegreeCorner_finiteSandwichSum21 S K i j n z
  have hz : z.val ∈ LinearMap.range (relativeCOSOrderedQuotientReadBackAmbient21 S K i j n) := by
    rw [hsum]
    apply BarTriangular.combination_mem
    intro w hw
    exact relativeCOSOrderedLiteralSandwich_mem_readBackRange21 S K i j n
      (FreeMonoid.toList w) (hdegree w hw)
  obtain ⟨q,hq⟩ := LinearMap.mem_range.mp hz
  exact ⟨q,Subtype.ext hq⟩

theorem relativeCOSOrderedQuotientReadBack_rightInverse21 (i j : Slot.{0}) (n : ℤ) :
    Function.RightInverse
      (fun z : ↥(relativeProjectedCorner21 S K i j ⊓ relativeNormalIntegralImage21 S K n) =>
        relativeCOSOrderedRawDetector_quotLift21 S K i j n z.val)
      (relativeCOSOrderedQuotientReadBack21 S K i j n) := by
  intro z
  obtain ⟨q,rfl⟩ := relativeCOSOrderedQuotientReadBack_surjective21 S K i j n z
  exact congrArg (fun q : RelativeCOSOrderedWordQuotient21 S K i j n =>
    relativeCOSOrderedQuotientReadBack21 S K i j n q)
    (relativeCOSOrderedQuotientReadBack_leftInverse21 S K i j n q)

#print axioms relativeCOSOrderedQuotientReadBack_surjective21
#print axioms relativeCOSOrderedQuotientReadBack_rightInverse21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
