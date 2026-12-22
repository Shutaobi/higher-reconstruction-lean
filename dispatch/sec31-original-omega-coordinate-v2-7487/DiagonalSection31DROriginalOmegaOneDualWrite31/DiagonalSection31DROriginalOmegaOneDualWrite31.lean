import HigherReconstruction.DiagonalSection31DROriginalOmegaOneDualCoordinate31
import HigherReconstruction.HRFormsComm

/-! The actual Sullivan quotient receives the two old polynomial
coordinates by a multiplicative interpretation of one square-zero variable.
This is the specified inverse direction on the *same* two generators. -/
noncomputable section
namespace HigherReconstruction.HRForms.Line
open scoped RightActions
variable {k : Type} [Field k] [CharZero k]

def dualWrite31 (k : Type) [Field k] (z : DualLine31 k) : Forms k 1 :=
  poly31 k z.fst + dpoly31 k z.snd

omit [CharZero k] in
theorem dualWrite_add31 (g h : DualLine31 k) :
    dualWrite31 k (g+h) = dualWrite31 k g + dualWrite31 k h := by
  simp only [dualWrite31, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, map_add]
  abel

theorem dualWrite_mul31 (g h : DualLine31 k) :
    dualWrite31 k (g*h) = dualWrite31 k g * dualWrite31 k h := by
  have ht : Hom 1 (dtime31 k) := Hom.form (0 : Fin 2)
  have hc₀ : dtime31 k * poly31 k h.fst = poly31 k h.fst * dtime31 k := by
    simpa [HigherReconstruction.OddRoof.DiscChart.Weight.χ] using ht.comm (poly_hom31 h.fst)
  have hc₁ : dtime31 k * poly31 k h.snd = poly31 k h.snd * dtime31 k := by
    simpa [HigherReconstruction.OddRoof.DiscChart.Weight.χ] using ht.comm (poly_hom31 h.snd)
  have hsq : dtime31 k * dtime31 k = 0 := ht.odd_square (by decide)
  have hz :
      (poly31 k g.snd * dtime31 k) * (poly31 k h.snd * dtime31 k) = 0 := by
    rw [mul_assoc, ← mul_assoc (dtime31 k), hc₁, mul_assoc, hsq, mul_zero, mul_zero]
  have hs : (g*h).snd = g.fst * h.snd + g.snd * h.fst := by
    rw [TrivSqZeroExt.snd_mul, op_smul_eq_mul]
    rfl
  change poly31 k (g*h).fst + (poly31 k (g*h).snd * dtime31 k) =
    (poly31 k g.fst + poly31 k g.snd * dtime31 k) *
      (poly31 k h.fst + poly31 k h.snd * dtime31 k)
  rw [TrivSqZeroExt.fst_mul, hs]
  simp only [map_mul, map_add, add_mul, mul_add, hz, add_zero]
  have eq₀ : (poly31 k g.fst * poly31 k h.snd) * dtime31 k =
      poly31 k g.fst * (poly31 k h.snd * dtime31 k) := mul_assoc _ _ _
  have eq₁ : (poly31 k g.snd * dtime31 k) * poly31 k h.fst =
      (poly31 k g.snd * poly31 k h.fst) * dtime31 k := by
    rw [mul_assoc, hc₀, ← mul_assoc]
  rw [eq₀, eq₁]
  abel

#print axioms dualWrite_add31
#print axioms dualWrite_mul31
end HigherReconstruction.HRForms.Line
end
