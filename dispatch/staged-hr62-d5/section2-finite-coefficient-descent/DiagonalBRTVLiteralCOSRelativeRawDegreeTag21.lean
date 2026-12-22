import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeRawIntegralRelations21
import Mathlib.Algebra.MonoidAlgebra.Basic

/-! The exact raw degree tag, with coefficients in the original relative
RingQuot and finite integer support. The tag is an algebraic witness for
degree separation, not a replacement for the quotient or a dg target. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (K : Type) [Field K]

abbrev RelativeNormalDegreeCoeffs21 := AddMonoidAlgebra (RelativeNormalBlockAlgebra21 S K) ℤ

def relativeRawDegreeTag21 :
    RawBlockAlgebra21 K (relativeRawDegreeIndex21 S) →ₐ[K] RelativeNormalDegreeCoeffs21 S K :=
  FreeAlgebra.lift K fun b => AddMonoidAlgebra.single (rawCobGeneratorWeight21 b)
    (relativeNormalBlockMk21 S K (bareBlock21 K b))

theorem relativeRawDegreeTag_block21 (b : NonemptyBlock21 (relativeRawDegreeIndex21 S)) :
    relativeRawDegreeTag21 S K (bareBlock21 K b) =
      AddMonoidAlgebra.single (rawCobGeneratorWeight21 b) (relativeNormalBlockMk21 S K (bareBlock21 K b)) :=
  FreeAlgebra.lift_ι_apply (R:=K) _ b

theorem relativeRawDegreeTag_nonempty21
    (w : List (Sigma (relativeRawDegreeIndex21 S))) (hw : w ≠ []) :
    relativeRawDegreeTag21 S K (bareCobOneBlock21 K w) =
      AddMonoidAlgebra.single (degree (susp (relativeRawDegreeIndex21 S)) w + 1)
        (relativeNormalBlockMk21 S K (bareCobOneBlock21 K w)) := by
  rw [bareCobOneBlock21,dif_neg hw]
  exact relativeRawDegreeTag_block21 S K ⟨w,hw⟩

theorem relativeRawDegreeTag_vertex21 (i : Slot.{0}) :
    relativeRawDegreeTag21 S K (bareCobOneBlock21 K [relativeRawUnitLetter21 S i]) =
      AddMonoidAlgebra.single 0 (relativeNormalBlockMk21 S K
        (bareCobOneBlock21 K [relativeRawUnitLetter21 S i])) := by
  rw [relativeRawDegreeTag_nonempty21 S K _ (List.cons_ne_nil _ _),relativeRawUnitWeight21 S i]

theorem relativeRawDegreeTag_word21 (bs : List (NonemptyBlock21 (relativeRawDegreeIndex21 S))) :
    relativeRawDegreeTag21 S K (rawCobBlockWord21 K bs) =
      AddMonoidAlgebra.single (rawCobBlockWeight21 bs)
        (relativeNormalBlockMk21 S K (rawCobBlockWord21 K bs)) := by
  induction bs with
  | nil =>
    change relativeRawDegreeTag21 S K 1 = AddMonoidAlgebra.single 0 (relativeNormalBlockMk21 S K 1)
    rw [map_one,map_one,AddMonoidAlgebra.one_def]
  | cons b bs ih =>
    change relativeRawDegreeTag21 S K (bareBlock21 K b * rawCobBlockWord21 K bs) =
      AddMonoidAlgebra.single (rawCobGeneratorWeight21 b + rawCobBlockWeight21 bs)
        (relativeNormalBlockMk21 S K (bareBlock21 K b * rawCobBlockWord21 K bs))
    rw [map_mul,relativeRawDegreeTag_block21,ih,AddMonoidAlgebra.single_mul_single,map_mul]

theorem relativeRawDegreeTag_hit21 (bs : List (NonemptyBlock21 (relativeRawDegreeIndex21 S))) :
    (relativeRawDegreeTag21 S K (rawCobBlockWord21 K bs)) (rawCobBlockWeight21 bs) =
      relativeNormalBlockMk21 S K (rawCobBlockWord21 K bs) :=
  (congrArg (fun x : RelativeNormalDegreeCoeffs21 S K => x (rawCobBlockWeight21 bs))
    (relativeRawDegreeTag_word21 S K bs)).trans Finsupp.single_eq_same

theorem relativeRawDegreeTag_miss21 (bs : List (NonemptyBlock21 (relativeRawDegreeIndex21 S)))
    {n : ℤ} (hn : n ≠ rawCobBlockWeight21 bs) :
    (relativeRawDegreeTag21 S K (rawCobBlockWord21 K bs)) n = 0 :=
  (congrArg (fun x : RelativeNormalDegreeCoeffs21 S K => x n)
    (relativeRawDegreeTag_word21 S K bs)).trans (Finsupp.single_eq_of_ne hn)

#print axioms relativeRawDegreeTag21
#print axioms relativeRawDegreeTag_block21
#print axioms relativeRawDegreeTag_nonempty21
#print axioms relativeRawDegreeTag_vertex21
#print axioms relativeRawDegreeTag_word21
#print axioms relativeRawDegreeTag_hit21
#print axioms relativeRawDegreeTag_miss21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
