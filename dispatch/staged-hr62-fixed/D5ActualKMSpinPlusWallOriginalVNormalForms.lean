import D5ActualKMSpinPlusWallNormalizedSigma
import Mathlib.Tactic.Ring

/-! The normalized actual V chart at the spin-plus wall has P=Q=0,
S=-b₀b₁b₂, and G=-(v+b₀)(v+b₁)(v+b₂). In particular the cancellation
with the true X′ does not assume the original Wire point is constant. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open Polynomial
universe u
variable (K : Type u) [Field K]

def actualKMSpinPlusHeadProduct : Polynomial (ActualKMSpinPlusWallBase K) :=
  (X + C (actualKMSpinPlusB K 0)) * (X + C (actualKMSpinPlusB K 1)) *
    (X + C (actualKMSpinPlusB K 2))

theorem actualKMSpinPlusWallVBaseRead_P :
    actualKMSpinPlusWallVBaseRead K (oldUP K) = 0 := by
  rcases actualKMSpinPlusSigma_reads K with ⟨_, h2, _, h4, _⟩
  simp only [oldUP, map_add, map_sub, map_mul, map_pow,
    actualKMSpinPlusWallVBaseRead_Z, actualKMSpinPlusWallVBaseRead_sigma]
  rw [h2, h4]
  simp only [map_add, map_sub, map_mul, map_neg, map_pow]
  ring

theorem actualKMSpinPlusWallVBaseRead_Q :
    actualKMSpinPlusWallVBaseRead K (oldUQ K) = 0 := by
  rcases actualKMSpinPlusSigma_reads K with ⟨h1, _, h3, _, h5⟩
  simp only [oldUQ, map_add, map_sub, map_mul, map_pow,
    actualKMSpinPlusWallVBaseRead_Z, actualKMSpinPlusWallVBaseRead_sigma]
  rw [h1, h3, h5]
  simp only [map_add, map_sub, map_mul, map_neg, map_pow]
  ring

theorem actualKMSpinPlusWallVBaseRead_S :
    actualKMSpinPlusWallVBaseRead K (oldUS K) =
      -C (actualKMSpinPlusB K 0 * actualKMSpinPlusB K 1 * actualKMSpinPlusB K 2) := by
  rcases actualKMSpinPlusSigma_reads K with ⟨h1, _, h3, _, _⟩
  simp only [oldUS, map_sub, map_mul, actualKMSpinPlusWallVBaseRead_Z, actualKMSpinPlusWallVBaseRead_sigma]
  rw [h1, h3]
  simp only [map_add, map_sub, map_mul, map_pow]
  ring

theorem actualKMSpinPlusWallVBaseRead_G :
    actualKMSpinPlusWallVBaseRead K (firstVParamG K) = -actualKMSpinPlusHeadProduct K := by
  rcases actualKMSpinPlusSigma_reads K with ⟨h1, h2, h3, _, _⟩
  simp only [firstVParamG, map_add, map_sub, map_mul, map_pow,
    actualKMSpinPlusWallVBaseRead_V, actualKMSpinPlusWallVBaseRead_Z, actualKMSpinPlusWallVBaseRead_sigma]
  rw [h1, h2, h3]
  simp only [actualKMSpinPlusHeadProduct, map_add, map_sub, map_mul, map_pow]
  ring

#print axioms actualKMSpinPlusWallVBaseRead_P
#print axioms actualKMSpinPlusWallVBaseRead_Q
#print axioms actualKMSpinPlusWallVBaseRead_S
#print axioms actualKMSpinPlusWallVBaseRead_G
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
