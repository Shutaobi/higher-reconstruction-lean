import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarUpper21

/-! Extract the actual linear differential and parity map from the
factored triangular map. The right diagonal is the identity by the
literal quotient surjection. Matrix multiplication gives the ordered
twisted Leibniz law; this does not assert degree or square zero. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k : Type} [Field k] {J : ℤ → Type} (u : Sigma J) {m : Ops k (Sigma J)}
  (st : StrictMinimal (susp J) u m)

def normalizedCobParity21 :
    NormalizedBlockAlgebra21 k u →ₐ[k] NormalizedBlockAlgebra21 k u :=
  (cosUpperLeft21 k _).comp (normalizedCobUpperEval21 u st)

def normalizedCobDifferential21 :
    NormalizedBlockAlgebra21 k u →ₗ[k] NormalizedBlockAlgebra21 k u :=
  (cosUpperOff21 k _).comp (normalizedCobUpperEval21 u st).toLinearMap

theorem normalizedCobParity_mk21 (x : RawBlockAlgebra21 k J) :
    normalizedCobParity21 u st (normalizedBlockMk21 (k:=k) u x) =
      normalizedBlockMk21 (k:=k) u (rawCobParity21 k J x) := by
  change cosUpperLeft21 k _ (normalizedCobUpperEval21 u st (normalizedBlockMk21 (k:=k) u x)) = _
  rw [normalizedCobUpperEval_mk21,projectedRawCobUpper_left21]

theorem normalizedCobDifferential_mk21 (x : RawBlockAlgebra21 k J) :
    normalizedCobDifferential21 u st (normalizedBlockMk21 (k:=k) u x) =
      normalizedBlockMk21 (k:=k) u (rawCobDifferential21 m x) := by
  change cosUpperOff21 k _ (normalizedCobUpperEval21 u st (normalizedBlockMk21 (k:=k) u x)) = _
  rw [normalizedCobUpperEval_mk21,projectedRawCobUpper_off21]

theorem normalizedCobUpper_right21 (y : NormalizedBlockAlgebra21 k u) :
    cosUpperRight21 k _ (normalizedCobUpperEval21 u st y) = y := by
  have h : Function.Surjective (normalizedBlockMk21 (k:=k) u) :=
    RingQuot.mkAlgHom_surjective k (BlockUnitRel21 k u)
  obtain ⟨x,rfl⟩ := h y
  rw [normalizedCobUpperEval_mk21,projectedRawCobUpper_right21]

theorem normalizedCobDifferential_block21 (b : NonemptyBlock21 J) :
    normalizedCobDifferential21 u st (normalizedBlock21 (k:=k) u b) =
      projectedCobBlockDifferential21 u m b.val := by
  change cosUpperOff21 k _ (normalizedCobUpperEval21 u st (normalizedBlock21 (k:=k) u b)) = _
  rw [normalizedCobUpperEval_onBlock21,cosUpperOff_mk21]

theorem normalizedCobDifferential_leibniz21 (x y : NormalizedBlockAlgebra21 k u) :
    normalizedCobDifferential21 u st (x*y) =
      normalizedCobDifferential21 u st x * y +
        normalizedCobParity21 u st x * normalizedCobDifferential21 u st y := by
  change cosUpperOff21 k _ (normalizedCobUpperEval21 u st (x*y)) =
    cosUpperOff21 k _ (normalizedCobUpperEval21 u st x) * y +
      cosUpperLeft21 k _ (normalizedCobUpperEval21 u st x) *
        cosUpperOff21 k _ (normalizedCobUpperEval21 u st y)
  rw [map_mul,cosUpperOff_mul21,normalizedCobUpper_right21,add_comm]

#print axioms normalizedCobParity21
#print axioms normalizedCobDifferential21
#print axioms normalizedCobParity_mk21
#print axioms normalizedCobDifferential_mk21
#print axioms normalizedCobUpper_right21
#print axioms normalizedCobDifferential_block21
#print axioms normalizedCobDifferential_leibniz21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
