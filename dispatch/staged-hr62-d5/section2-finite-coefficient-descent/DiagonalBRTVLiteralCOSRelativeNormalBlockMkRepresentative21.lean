import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeNormalBlockRing21
import Mathlib.Algebra.RingQuot

/-! The representative of the original μ in the original ordinary
RingQuot's public carrier. There is no change of quotient relation. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (K : Type) [Field K]

theorem relativeNormalBlockMk_toQuot21 (x : RawBlockAlgebra21 K (relativeRawDegreeIndex21 S)) :
    (relativeNormalBlockMk21 S K x).toQuot =
      Quot.mk (RingQuot.Rel (RelativeNormalBlockRel21 S K)) x := by
  simp [relativeNormalBlockMk21, RingQuot.mkAlgHom_def, RingQuot.mkRingHom_def]

#print axioms relativeNormalBlockMk_toQuot21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
