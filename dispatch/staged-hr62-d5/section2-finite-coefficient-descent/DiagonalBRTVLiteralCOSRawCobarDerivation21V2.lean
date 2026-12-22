import HigherReconstruction.DiagonalBRTVLiteralCOSUpperMatrixLeibniz21
import HigherReconstruction.DiagonalBRTVLiteralCOSSourceBlockDifferential21

/-! The raw normalized-envelope presentation has an actual signed
derivation before quotienting. The free algebra maps a generator to
the upper triangular matrix (parity times generator, given source
block formula, generator). No stability or square-zero is assumed. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k : Type} [Field k] {J : ℤ → Type}

def rawCobParity21 (k : Type) [Field k] (J : ℤ → Type) :
    RawBlockAlgebra21 k J →ₐ[k] RawBlockAlgebra21 k J :=
  FreeAlgebra.lift k fun b =>
    koszulSign k (degree (susp J) b.val + 1) • bareBlock21 k b

theorem rawCobParity_block21 (b : NonemptyBlock21 J) :
    rawCobParity21 k J (bareBlock21 k b) =
      koszulSign k (degree (susp J) b.val + 1) • bareBlock21 k b :=
  FreeAlgebra.lift_ι_apply (R:=k) _ b

def rawCobUpperEval21 (m : Ops k (Sigma J)) :
    RawBlockAlgebra21 k J →ₐ[k] CosUpper21 k (RawBlockAlgebra21 k J) :=
  FreeAlgebra.lift k fun b => cosUpperMk21 k _
    (rawCobParity21 k J (bareBlock21 k b)) (bareCobBlockDifferential21 m b.val) (bareBlock21 k b)

theorem rawCobUpperEval_block21 (m : Ops k (Sigma J)) (b : NonemptyBlock21 J) :
    rawCobUpperEval21 m (bareBlock21 k b) = cosUpperMk21 k _
      (rawCobParity21 k J (bareBlock21 k b)) (bareCobBlockDifferential21 m b.val) (bareBlock21 k b) :=
  FreeAlgebra.lift_ι_apply (R:=k) _ b

theorem rawCobUpper_left21 (m : Ops k (Sigma J)) :
    (cosUpperLeft21 k _).comp (rawCobUpperEval21 m) = rawCobParity21 k J := by
  apply FreeAlgebra.hom_ext
  funext b
  change cosUpperLeft21 k _ (rawCobUpperEval21 m (bareBlock21 k b)) = _
  rw [rawCobUpperEval_block21,cosUpperLeft_mk21]
  simp only [Function.comp_def,bareBlock21]

theorem rawCobUpper_right21 (m : Ops k (Sigma J)) :
    (cosUpperRight21 k _).comp (rawCobUpperEval21 m) = AlgHom.id k (RawBlockAlgebra21 k J) := by
  apply FreeAlgebra.hom_ext
  funext b
  change cosUpperRight21 k _ (rawCobUpperEval21 m (bareBlock21 k b)) = bareBlock21 k b
  rw [rawCobUpperEval_block21,cosUpperRight_mk21]

def rawCobDifferential21 (m : Ops k (Sigma J)) :
    RawBlockAlgebra21 k J →ₗ[k] RawBlockAlgebra21 k J :=
  (cosUpperOff21 k _).comp (rawCobUpperEval21 m).toLinearMap

theorem rawCobDifferential_block21 (m : Ops k (Sigma J)) (b : NonemptyBlock21 J) :
    rawCobDifferential21 m (bareBlock21 k b) = bareCobBlockDifferential21 m b.val := by
  change cosUpperOff21 k _ (rawCobUpperEval21 m (bareBlock21 k b)) = _
  rw [rawCobUpperEval_block21,cosUpperOff_mk21]

theorem rawCobDifferential_leibniz21 (m : Ops k (Sigma J)) (x y : RawBlockAlgebra21 k J) :
    rawCobDifferential21 m (x*y) = rawCobDifferential21 m x * y +
      rawCobParity21 k J x * rawCobDifferential21 m y := by
  have hx : cosUpperLeft21 k _ (rawCobUpperEval21 m x) = rawCobParity21 k J x :=
    congrArg (fun q : RawBlockAlgebra21 k J →ₐ[k] RawBlockAlgebra21 k J => q x) (rawCobUpper_left21 m)
  have hy : cosUpperRight21 k _ (rawCobUpperEval21 m y) = y :=
    congrArg (fun q : RawBlockAlgebra21 k J →ₐ[k] RawBlockAlgebra21 k J => q y) (rawCobUpper_right21 m)
  change cosUpperOff21 k _ (rawCobUpperEval21 m (x*y)) =
    cosUpperOff21 k _ (rawCobUpperEval21 m x) * y +
      rawCobParity21 k J x * cosUpperOff21 k _ (rawCobUpperEval21 m y)
  rw [map_mul,cosUpperOff_mul21,hx,hy,add_comm]

#print axioms rawCobParity_block21
#print axioms rawCobUpper_left21
#print axioms rawCobUpper_right21
#print axioms rawCobDifferential21
#print axioms rawCobDifferential_block21
#print axioms rawCobDifferential_leibniz21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
