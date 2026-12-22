import HigherReconstruction.DiagonalBRTVLiteralCOSProjectedRawUpperRelations21
import HigherReconstruction.DiagonalBRTVLiteralCOSSourceHighUnitAssembly21

/-! The exact projected raw triangular map respects the two defining
relations of the original normalized block quotient. Its factor is an
algebra map to the same triangular algebra with normalized entries.
No grading or differential square is required for this descent. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k : Type} [Field k] {J : ℤ → Type} (u : Sigma J) {m : Ops k (Sigma J)}

def normalizedCobUpperEval21 (st : StrictMinimal (susp J) u m) :
    NormalizedBlockAlgebra21 k u →ₐ[k] CosUpper21 k (NormalizedBlockAlgebra21 k u) :=
  RingQuot.liftAlgHom k ⟨projectedRawCobUpper21 u m, by
    intro a b h
    cases h with
    | unit => exact projectedRawCobUpper_unitRelation21 u st
    | high c hu hn =>
      exact (projectedRawCobUpper_highRelation_iff21 (m:=m) u c hu hn).mpr
        (projectedCobBlockDifferential_high21 u st c.val hu hn)⟩

theorem normalizedCobUpperEval_mk21 (st : StrictMinimal (susp J) u m)
    (x : RawBlockAlgebra21 k J) :
    normalizedCobUpperEval21 u st (normalizedBlockMk21 (k:=k) u x) =
      projectedRawCobUpper21 u m x := by
  change normalizedCobUpperEval21 u st (RingQuot.mkAlgHom k (BlockUnitRel21 k u) x) = _
  rw [normalizedCobUpperEval21,RingQuot.liftAlgHom_mkAlgHom_apply]

theorem normalizedCobUpperEval_comp_mk21 (st : StrictMinimal (susp J) u m) :
    (normalizedCobUpperEval21 u st).comp (normalizedBlockMk21 (k:=k) u) =
      projectedRawCobUpper21 u m :=
  AlgHom.ext (normalizedCobUpperEval_mk21 u st)

theorem normalizedCobUpperEval_onBlock21 (st : StrictMinimal (susp J) u m)
    (b : NonemptyBlock21 J) :
    normalizedCobUpperEval21 u st (normalizedBlock21 (k:=k) u b) =
      cosUpperMk21 k (NormalizedBlockAlgebra21 k u)
        (normalizedBlockMk21 (k:=k) u (rawCobParity21 k J (bareBlock21 k b)))
        (projectedCobBlockDifferential21 u m b.val) (normalizedBlock21 (k:=k) u b) :=
  (normalizedCobUpperEval_mk21 u st (bareBlock21 k b)).trans
    (projectedRawCobUpper_block21 u m b)

#print axioms normalizedCobUpperEval21
#print axioms normalizedCobUpperEval_mk21
#print axioms normalizedCobUpperEval_comp_mk21
#print axioms normalizedCobUpperEval_onBlock21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
