import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeNormalCobDifferential21

/-! The ordered Leibniz law on the exact relative quotient, whenever
the original differential check holds. The left diagonal is the
existing relative parity, not a new grading or sign map. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (K : Type) [Field K]
variable {m : Ops K S.labels.Label}
    (hd : relativeNormalRelationSpan21 S K ≤ LinearMap.ker (relativeProjectedRawDLinear21 S K m))

theorem relativeNormalCobUpper_left21 (z : RelativeNormalBlockAlgebra21 S K) :
    cosUpperLeft21 K _ (relativeNormalCobUpperEval21 S K hd z) = relativeNormalParity21 S K z := by
  have hsurj : Function.Surjective (relativeNormalBlockMk21 S K) :=
    RingQuot.mkAlgHom_surjective K (RelativeNormalBlockRel21 S K)
  obtain ⟨x,rfl⟩ := hsurj z
  rw [relativeNormalCobUpperEval_mk21,relativeProjectedRawUpper_left21,relativeNormalParity_mk21]

theorem relativeNormalCobUpper_right21 (z : RelativeNormalBlockAlgebra21 S K) :
    cosUpperRight21 K _ (relativeNormalCobUpperEval21 S K hd z) = z := by
  have hsurj : Function.Surjective (relativeNormalBlockMk21 S K) :=
    RingQuot.mkAlgHom_surjective K (RelativeNormalBlockRel21 S K)
  obtain ⟨x,rfl⟩ := hsurj z
  rw [relativeNormalCobUpperEval_mk21,relativeProjectedRawUpper_right21]

theorem relativeNormalCobDifferential_leibniz21 (x y : RelativeNormalBlockAlgebra21 S K) :
    relativeNormalCobDifferential21 S K hd (x*y) =
      relativeNormalCobDifferential21 S K hd x * y +
        relativeNormalParity21 S K x * relativeNormalCobDifferential21 S K hd y := by
  change cosUpperOff21 K _ (relativeNormalCobUpperEval21 S K hd (x*y)) =
    cosUpperOff21 K _ (relativeNormalCobUpperEval21 S K hd x) * y +
      relativeNormalParity21 S K x * cosUpperOff21 K _ (relativeNormalCobUpperEval21 S K hd y)
  rw [map_mul,cosUpperOff_mul21,relativeNormalCobUpper_left21,relativeNormalCobUpper_right21,add_comm]

#print axioms relativeNormalCobUpper_left21
#print axioms relativeNormalCobUpper_right21
#print axioms relativeNormalCobDifferential_leibniz21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
