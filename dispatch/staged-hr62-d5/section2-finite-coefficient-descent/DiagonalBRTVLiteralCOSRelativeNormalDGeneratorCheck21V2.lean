import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeProjectedAbsorbD21
import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeNormalRelationSpan21

/-! Exhaust the six actual ordinary relative generators. The still
separate inputs are exactly derivative endpoint preservation for a
composable block, off-block zero, and high-unit zero, on this same
quotient projection. No factorization is claimed by this check. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open scoped Classical
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (K : Type) [Field K]
variable {m : Ops K S.labels.Label}

theorem relativeProjectedRawD_respectsRel_ofGenerators21
    (st : Objectwise S.matrixIncidence S.labels.degree S.unitLabel m)
    (hpath : ∀ (i j : Slot.{0}) (b : NonemptyBlock21 (relativeRawDegreeIndex21 S)),
      S.matrixIncidence.Path i j (relativeOldBlock21 S b) →
        let z := relativeProjectedRawDLinear21 S K m (bareBlock21 K b)
        relativeProjectedVertex21 S K i * z = z ∧ z * relativeProjectedVertex21 S K j = z)
    (hoff : ∀ b : NonemptyBlock21 (relativeRawDegreeIndex21 S),
      (¬ ∃ i j, S.matrixIncidence.Path i j (relativeOldBlock21 S b)) →
        relativeProjectedRawDLinear21 S K m (bareBlock21 K b) = 0)
    (hhigh : ∀ (i : Slot.{0}) (b : NonemptyBlock21 (relativeRawDegreeIndex21 S)),
      relativeRawUnitLetter21 S i ∈ b.val → 2 ≤ b.val.length →
        relativeProjectedRawDLinear21 S K m (bareBlock21 K b) = 0)
    {x y : RawBlockAlgebra21 K (relativeRawDegreeIndex21 S)}
    (h : RelativeNormalBlockRel21 S K x y) :
    relativeProjectedRawDLinear21 S K m x = relativeProjectedRawDLinear21 S K m y := by
  cases h with
  | vertex i =>
    change relativeNormalBlockMk21 S K (rawCobDifferential21 (relativeRawOps21 S m)
      (bareCobOneBlock21 K [relativeRawUnitLetter21 S i] *
        bareCobOneBlock21 K [relativeRawUnitLetter21 S i])) =
      relativeNormalBlockMk21 S K (rawCobDifferential21 (relativeRawOps21 S m)
        (bareCobOneBlock21 K [relativeRawUnitLetter21 S i]))
    rw [relativeRawDifferential_unitsMul21 S st i i, relativeRawDifferential_unit21 S st i]
  | orthogonal i j _ =>
    change relativeNormalBlockMk21 S K (rawCobDifferential21 (relativeRawOps21 S m)
      (bareCobOneBlock21 K [relativeRawUnitLetter21 S i] *
        bareCobOneBlock21 K [relativeRawUnitLetter21 S j])) =
      relativeNormalBlockMk21 S K (rawCobDifferential21 (relativeRawOps21 S m) 0)
    simp only [relativeRawDifferential_unitsMul21 S st i j, map_zero]
  | left i j b hp =>
    have hb : bareCobOneBlock21 K b.val = bareBlock21 K b := by
      rw [bareCobOneBlock21,dif_neg b.property]
    have e := relativeProjected_dLeftAbsorb_compare21 S st i b.val
    rw [hb] at e
    exact e.trans (hpath i j b hp).1
  | right i j b hp =>
    have hb : bareCobOneBlock21 K b.val = bareBlock21 K b := by
      rw [bareCobOneBlock21,dif_neg b.property]
    have e := relativeProjected_dRightAbsorb_compare21 S st j b.val
    rw [hb] at e
    exact e.trans (hpath i j b hp).2
  | off b hp => exact (hoff b hp).trans (map_zero _).symm
  | high i b hu hl => exact (hhigh i b hu hl).trans (map_zero _).symm

#print axioms relativeProjectedRawD_respectsRel_ofGenerators21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
