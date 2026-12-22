import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeNormalWordNoPath21
import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeOrderedEndpointDegreeWordFilter21

/-! Rejection at the true integral degree of an original sandwiched
word cannot be caused by a degree mismatch. The exact endpoint
filter thus turns it into genuine μ-vanishing of that one raw word. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (K : Type) [Field K]

theorem relativeCOSOrderedLiteralSandwich_reject_mu_zero21 (i j : Slot.{0}) (n : ℤ)
    (bs : List (NonemptyBlock21 (relativeRawDegreeIndex21 S)))
    (hn : rawCobBlockWeight21 bs = n)
    (h : ¬relativeCOSOrderedDetectorAccepts21 S i j n
      (FreeMonoid.ofList (relativeCOSOrderedLiteralSandwichWord21 S i j bs))) :
    relativeNormalBlockMk21 S K
      (rawCobBlockWord21 K (relativeCOSOrderedLiteralSandwichWord21 S i j bs)) = 0 := by
  apply relativeCOSNormalWord_noPath_zero21 S K _
  · exact List.cons_ne_nil _ _
  · rintro ⟨p,q,hpath⟩
    have hp := (relativeCOSOrderedLiteralSandwich_pathEnds21 S i j bs hpath).2.2
    exact h ((relativeCOSOrderedLiteralSandwich_accepts_iff21 S i j i j n bs).2 ⟨rfl,rfl,hp,hn⟩)

#print axioms relativeCOSOrderedLiteralSandwich_reject_mu_zero21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
