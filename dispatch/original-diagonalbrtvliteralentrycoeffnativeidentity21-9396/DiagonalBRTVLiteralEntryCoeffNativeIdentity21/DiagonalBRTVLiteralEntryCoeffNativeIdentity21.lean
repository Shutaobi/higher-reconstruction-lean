import HigherReconstruction.DiagonalBRTVLiteralFixedDegreeScalarDifferential21
import HigherReconstruction.DiagonalBRTVEntryFormula

/-! The true degree-zero identity for the exact literal coefficient-refold
(and not a unit in a differently chosen ordinary End model). -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open Characteristic.Upper
universe u v w z
variable {A : Type u} {B : Type v} [CommRing A] [CommRing B]
  {k : Type w} {K : Type z} [Field k] [Field K]
variable (g : A →+* B) (φ : k →+* A) (ψ : K →+* B) {f : A}

theorem literalEntryCoeffNativeSlot_id21 (Q : Label f) :
    literalEntryCoeffNativeSlot21 g φ ψ Q Q 0 ((literal φ f).dg.id Q) =
      (literal ψ (g f)).dg.id (literalEntryCoeffLabel21 g Q) := by
  classical
  apply literalMatrixRaw_injective31 ψ (literalEntryCoeffLabel21 g Q) (literalEntryCoeffLabel21 g Q) 0
  rw [literalEntryCoeffNativeSlot_raw21 g φ ψ Q Q 0 ((literal φ f).dg.id Q),
    entry_id φ Q, entry_id ψ (literalEntryCoeffLabel21 g Q)]
  ext a b : 1
  change g ((1 : Matrix Q.down.size.idx Q.down.size.idx A) a b) =
    (1 : Matrix Q.down.size.idx Q.down.size.idx B) a b
  by_cases h : a = b <;> simp [Matrix.one_apply,h]

#print axioms literalEntryCoeffNativeSlot_id21
end HigherReconstruction.PointRecovery.Morita.Z2
end
