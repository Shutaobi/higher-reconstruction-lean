import HigherReconstruction.DiagonalBRTVLiteralCOSUpperMatrixMap21
import HigherReconstruction.DiagonalBRTVLiteralCOSRawCobarDerivation21

/-! Project the exact existing raw triangular map entrywise through the
original normalized block map. The source here is still the raw free
algebra: no quotient descent is used to define this map. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k : Type} [Field k] {J : ℤ → Type} (u : Sigma J)
  (m : Ops k (Sigma J))

def projectedRawCobUpper21 : RawBlockAlgebra21 k J →ₐ[k] CosUpper21 k (NormalizedBlockAlgebra21 k u) :=
  (cosUpperMap21 (normalizedBlockMk21 (k:=k) u)).comp (rawCobUpperEval21 m)

theorem projectedRawCobUpper_left21 (x : RawBlockAlgebra21 k J) :
    cosUpperLeft21 k _ (projectedRawCobUpper21 u m x) =
      normalizedBlockMk21 (k:=k) u (rawCobParity21 k J x) := by
  calc
    _ = normalizedBlockMk21 (k:=k) u (cosUpperLeft21 k _ (rawCobUpperEval21 m x)) :=
      cosUpperMap_val21 (normalizedBlockMk21 (k:=k) u) (rawCobUpperEval21 m x) 0 0
    _ = _ := congrArg (fun z => normalizedBlockMk21 (k:=k) u z)
      (congrArg (fun f : RawBlockAlgebra21 k J →ₐ[k] RawBlockAlgebra21 k J => f x)
        (rawCobUpper_left21 m))

theorem projectedRawCobUpper_right21 (x : RawBlockAlgebra21 k J) :
    cosUpperRight21 k _ (projectedRawCobUpper21 u m x) = normalizedBlockMk21 (k:=k) u x := by
  calc
    _ = normalizedBlockMk21 (k:=k) u (cosUpperRight21 k _ (rawCobUpperEval21 m x)) :=
      cosUpperMap_val21 (normalizedBlockMk21 (k:=k) u) (rawCobUpperEval21 m x) 1 1
    _ = _ := congrArg (fun z => normalizedBlockMk21 (k:=k) u z)
      (congrArg (fun f : RawBlockAlgebra21 k J →ₐ[k] RawBlockAlgebra21 k J => f x)
        (rawCobUpper_right21 m))

theorem projectedRawCobUpper_off21 (x : RawBlockAlgebra21 k J) :
    cosUpperOff21 k _ (projectedRawCobUpper21 u m x) =
      normalizedBlockMk21 (k:=k) u (rawCobDifferential21 m x) :=
  cosUpperMap_val21 (normalizedBlockMk21 (k:=k) u) (rawCobUpperEval21 m x) 0 1

theorem projectedRawCobUpper_block21 (b : NonemptyBlock21 J) :
    projectedRawCobUpper21 u m (bareBlock21 k b) =
      cosUpperMk21 k (NormalizedBlockAlgebra21 k u)
        (normalizedBlockMk21 (k:=k) u (rawCobParity21 k J (bareBlock21 k b)))
        (projectedCobBlockDifferential21 u m b.val) (normalizedBlock21 (k:=k) u b) := by
  change cosUpperMap21 (normalizedBlockMk21 (k:=k) u)
    (rawCobUpperEval21 m (bareBlock21 k b)) = _
  simp only [rawCobUpperEval_block21,cosUpperMap_mk21,projectedCobBlockDifferential21,normalizedBlock21]

#print axioms projectedRawCobUpper_left21
#print axioms projectedRawCobUpper_right21
#print axioms projectedRawCobUpper_off21
#print axioms projectedRawCobUpper_block21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
