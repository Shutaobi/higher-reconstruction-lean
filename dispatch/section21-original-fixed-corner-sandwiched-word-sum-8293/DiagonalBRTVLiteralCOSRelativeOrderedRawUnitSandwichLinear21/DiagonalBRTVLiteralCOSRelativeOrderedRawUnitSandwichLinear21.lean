import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeRawIntegralRelations21
import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeOrderedRawRelationWordReads21

/-! The literal two-local-unit sandwich is linear on the original
raw block algebra, preserves its existing homogeneous degree, and
on a pure word just adjoins those two original singleton blocks. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (K : Type) [Field K]

def relativeCOSOrderedRawUnitSandwich21 (i j : Slot.{0}) :
    RawBlockAlgebra21 K (relativeRawDegreeIndex21 S) →ₗ[K]
      RawBlockAlgebra21 K (relativeRawDegreeIndex21 S) where
  toFun x := bareCobOneBlock21 K [relativeRawUnitLetter21 S i] * x *
    bareCobOneBlock21 K [relativeRawUnitLetter21 S j]
  map_add' x y := by simp only [mul_add, add_mul]
  map_smul' a x := by
    change bareCobOneBlock21 K [relativeRawUnitLetter21 S i] * (a • x) *
        bareCobOneBlock21 K [relativeRawUnitLetter21 S j] =
      a • (bareCobOneBlock21 K [relativeRawUnitLetter21 S i] * x *
        bareCobOneBlock21 K [relativeRawUnitLetter21 S j])
    rw [mul_smul_comm, smul_mul_assoc]

theorem relativeCOSOrderedRawUnitSandwich_apply21 (i j : Slot.{0})
    (x : RawBlockAlgebra21 K (relativeRawDegreeIndex21 S)) :
    relativeCOSOrderedRawUnitSandwich21 S K i j x =
      bareCobOneBlock21 K [relativeRawUnitLetter21 S i] * x *
        bareCobOneBlock21 K [relativeRawUnitLetter21 S j] :=
  rfl

theorem relativeCOSOrderedRawUnitSandwich_memIntegral21 (i j : Slot.{0}) (n : ℤ)
    {x : RawBlockAlgebra21 K (relativeRawDegreeIndex21 S)}
    (hx : x ∈ rawCobIntegralPiece21 K (relativeRawDegreeIndex21 S) n) :
    relativeCOSOrderedRawUnitSandwich21 S K i j x ∈
      rawCobIntegralPiece21 K (relativeRawDegreeIndex21 S) n := by
  rw [relativeCOSOrderedRawUnitSandwich_apply21 S K i j x]
  have h := rawCobIntegralPiece_mul21 (k:=K)
    (rawCobIntegralPiece_mul21 (k:=K) (relativeRawIntegralPiece_vertex21 S K i) hx)
    (relativeRawIntegralPiece_vertex21 S K j)
  simpa only [zero_add, add_zero] using h

theorem relativeCOSOrderedRawUnitSandwich_onWord21 (i j : Slot.{0})
    (bs : List (NonemptyBlock21 (relativeRawDegreeIndex21 S))) :
    relativeCOSOrderedRawUnitSandwich21 S K i j (rawCobBlockWord21 K bs) =
      rawCobBlockWord21 K (relativeCOSLocalUnitBlock21 S i ::
        (bs ++ [relativeCOSLocalUnitBlock21 S j])) := by
  rw [relativeCOSOrderedRawUnitSandwich_apply21 S K i j]
  symm
  simpa only [relativeCOSRawOrdinaryWord_single21 S K, relativeCOSRawOrdinaryUnit_bareBlock21 S K] using
    relativeCOSRawOrdinaryWord_sandwich21 S K [relativeCOSLocalUnitBlock21 S i] bs
      [relativeCOSLocalUnitBlock21 S j]

#print axioms relativeCOSOrderedRawUnitSandwich21
#print axioms relativeCOSOrderedRawUnitSandwich_apply21
#print axioms relativeCOSOrderedRawUnitSandwich_memIntegral21
#print axioms relativeCOSOrderedRawUnitSandwich_onWord21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
