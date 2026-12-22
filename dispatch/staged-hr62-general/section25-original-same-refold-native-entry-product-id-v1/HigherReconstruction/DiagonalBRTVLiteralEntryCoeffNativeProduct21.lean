import HigherReconstruction.DiagonalBRTVLiteralFixedDegreeScalarDifferential21
import HigherReconstruction.DiagonalBRTVEntryFormula

/-! Composition on the exact literal coefficient-refold used by the
actual native tensor chain. In raw entries the outer labels may have
different shapes, and multiplication is the actual rectangular product. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open Characteristic.Upper
universe u v w z
variable {A : Type u} {B : Type v} [CommRing A] [CommRing B]
  {k : Type w} {K : Type z} [Field k] [Field K]
variable (g : A →+* B) (φ : k →+* A) (ψ : K →+* B) {f : A}

private theorem literalNativeEntryRectangularMapMul21 {Q T U : Type*} [Fintype T]
    (x : Matrix U T A) (y : Matrix T Q A) :
    (x * y).map g = x.map g * y.map g := by
  ext a b : 1
  change g ((x * y) a b) = (x.map g * y.map g) a b
  simp only [Matrix.mul_apply,Matrix.map_apply,map_sum,map_mul]

theorem literalEntryCoeffNativeSlot_mul21 (Q T U : Label f)
    {i j n : ℤ} (e : i+j=n) (x : ((literal φ f).dg.hom T U).X i)
    (y : ((literal φ f).dg.hom Q T).X j) :
    (literal ψ (g f)).dg.m e (literalEntryCoeffNativeSlot21 g φ ψ T U i x)
      (literalEntryCoeffNativeSlot21 g φ ψ Q T j y) =
    literalEntryCoeffNativeSlot21 g φ ψ Q U n ((literal φ f).dg.m e x y) := by
  apply literalMatrixRaw_injective31 ψ (literalEntryCoeffLabel21 g Q) (literalEntryCoeffLabel21 g U) n
  rw [entry_mul ψ e,
    literalEntryCoeffNativeSlot_raw21 g φ ψ T U i x,
    literalEntryCoeffNativeSlot_raw21 g φ ψ Q T j y,
    literalEntryCoeffNativeSlot_raw21 g φ ψ Q U n ((literal φ f).dg.m e x y),
    entry_mul φ e]
  let xm : Matrix U.down.size.idx T.down.size.idx A := raw φ (q:=T) (r:=U) (n:=i) x
  let ym : Matrix T.down.size.idx Q.down.size.idx A := raw φ (q:=Q) (r:=T) (n:=j) y
  exact (literalNativeEntryRectangularMapMul21 g xm ym).symm

#print axioms literalEntryCoeffNativeSlot_mul21
end HigherReconstruction.PointRecovery.Morita.Z2
end
