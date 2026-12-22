import HigherReconstruction.DiagonalBRTVLiteralCOSProjectedRawUpper21
import HigherReconstruction.DiagonalBRTVLiteralCOSRawCobarParity21

/-! Read the two literal defining relations after the same entrywise
projection. The high generator has zero diagonals; its exact remaining
condition is the projected source differential, not a supplied axiom. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k : Type} [Field k] {J : ℤ → Type} (u : Sigma J)
  {m : Ops k (Sigma J)}

theorem projectedRawCobUpper_unitRelation21 (st : StrictMinimal (susp J) u m) :
    projectedRawCobUpper21 u m (bareBlock21 k (unitBlock21 u)) = projectedRawCobUpper21 u m 1 := by
  have h : projectedCobBlockDifferential21 u m (unitBlock21 u).val = 0 :=
    projectedCobBlockDifferential_singleton21 u m st.minimal u
  rw [projectedRawCobUpper_block21,rawCobParity_unitProjection21 u st,h,
    normalizedBlock_unit21,map_one]
  exact cosUpperMk_one21 k _

theorem projectedRawCobUpper_highRelation_iff21 (b : NonemptyBlock21 J)
    (hu : u ∈ b.val) (hn : 2 ≤ b.val.length) :
    projectedRawCobUpper21 u m (bareBlock21 k b) = projectedRawCobUpper21 u m 0 ↔
      projectedCobBlockDifferential21 u m b.val = 0 := by
  rw [projectedRawCobUpper_block21,rawCobParity_highProjection21 u b hu hn,
    normalizedBlock_high21 (k:=k) u b hu hn,map_zero]
  constructor
  · intro h
    have e := congrArg (fun X : CosUpper21 k (NormalizedBlockAlgebra21 k u) => cosUpperOff21 k _ X) h
    simpa only [cosUpperOff_mk21,map_zero] using e
  · intro h
    rw [h]
    exact cosUpperMk_zero21 k _

#print axioms projectedRawCobUpper_unitRelation21
#print axioms projectedRawCobUpper_highRelation_iff21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
