import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeOrderedReadBackRelations21

/-! Raw readings of the literal middle blocks for the actual six
ordinary relations. These identities occur before μ. They neither
erase a unit nor declare a RingQuot congruence. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (K : Type) [Field K]

theorem relativeCOSRawOrdinaryWord_append21
    (pre post : List (NonemptyBlock21 (relativeRawDegreeIndex21 S))) :
    rawCobBlockWord21 K (pre ++ post) = rawCobBlockWord21 K pre * rawCobBlockWord21 K post := by
  simp only [rawCobBlockWord21, List.map_append, List.prod_append]

theorem relativeCOSRawOrdinaryWord_sandwich21
    (pre mid post : List (NonemptyBlock21 (relativeRawDegreeIndex21 S))) :
    rawCobBlockWord21 K (pre ++ (mid ++ post)) =
      rawCobBlockWord21 K pre * rawCobBlockWord21 K mid * rawCobBlockWord21 K post := by
  simp only [relativeCOSRawOrdinaryWord_append21 S K, mul_assoc]

theorem relativeCOSRawOrdinaryWord_single21
    (b : NonemptyBlock21 (relativeRawDegreeIndex21 S)) :
    rawCobBlockWord21 K [b] = bareBlock21 K b :=
  mul_one _

theorem relativeCOSRawOrdinaryWord_pair21
    (b c : NonemptyBlock21 (relativeRawDegreeIndex21 S)) :
    rawCobBlockWord21 K [b,c] = bareBlock21 K b * bareBlock21 K c := by
  simpa only [relativeCOSRawOrdinaryWord_single21 S K] using
    relativeCOSRawOrdinaryWord_append21 S K [b] [c]

theorem relativeCOSRawOrdinaryUnit_bareBlock21 (t : Slot.{0}) :
    bareBlock21 K (relativeCOSLocalUnitBlock21 S t) =
      bareCobOneBlock21 K [relativeRawUnitLetter21 S t] := by
  simp only [relativeCOSLocalUnitBlock21, bareCobOneBlock21, dif_neg (List.cons_ne_nil _ _)]

#print axioms relativeCOSRawOrdinaryWord_append21
#print axioms relativeCOSRawOrdinaryWord_sandwich21
#print axioms relativeCOSRawOrdinaryWord_single21
#print axioms relativeCOSRawOrdinaryWord_pair21
#print axioms relativeCOSRawOrdinaryUnit_bareBlock21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
