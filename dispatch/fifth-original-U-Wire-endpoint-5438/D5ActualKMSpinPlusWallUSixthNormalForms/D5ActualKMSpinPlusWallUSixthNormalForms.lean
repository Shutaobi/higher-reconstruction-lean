import D5ActualKMSpinPlusWallUSixthBase
import D5ActualKMSpinPlusWallOriginalVNormalForms

/-! Compare P,Q,S on the original U and V presentations using only
the identical Z and Cartan reads. No identification of the distinct
U and V affine coordinates is asserted. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open Polynomial
universe u
variable (K : Type u) [Field K]

private theorem actualKMSpinPlusWallUSixthBaseRead_sigma (n : ℕ) :
    actualKMSpinPlusWallUSixthBaseRead K (oldUSigma K n) = actualKMSpinPlusWallVBaseRead K (oldUSigma K n) :=
  (originalKMSigma_read_literal_constants K _ (actualKMSpinPlusB K) (actualKMSpinPlusWallUSixthBaseRead_root K) n).trans
    (actualKMSpinPlusWallVBaseRead_sigma K n).symm

private theorem actualKMSpinPlusWallUSixthBaseRead_Z_same :
    actualKMSpinPlusWallUSixthBaseRead K (oldUZ K) = actualKMSpinPlusWallVBaseRead K (oldUZ K) :=
  (actualKMSpinPlusWallUSixthBaseRead_Z K).trans (actualKMSpinPlusWallVBaseRead_Z K).symm

theorem actualKMSpinPlusWallUSixthBaseRead_P :
    actualKMSpinPlusWallUSixthBaseRead K (oldUP K) = 0 := by
  calc
    _ = actualKMSpinPlusWallVBaseRead K (oldUP K) := by
      simp only [oldUP, map_add, map_sub, map_mul, map_pow,
        actualKMSpinPlusWallUSixthBaseRead_sigma, actualKMSpinPlusWallUSixthBaseRead_Z_same]
    _ = _ := actualKMSpinPlusWallVBaseRead_P K

theorem actualKMSpinPlusWallUSixthBaseRead_Q :
    actualKMSpinPlusWallUSixthBaseRead K (oldUQ K) = 0 := by
  calc
    _ = actualKMSpinPlusWallVBaseRead K (oldUQ K) := by
      simp only [oldUQ, map_add, map_sub, map_mul, map_pow,
        actualKMSpinPlusWallUSixthBaseRead_sigma, actualKMSpinPlusWallUSixthBaseRead_Z_same]
    _ = _ := actualKMSpinPlusWallVBaseRead_Q K

theorem actualKMSpinPlusWallUSixthBaseRead_S :
    actualKMSpinPlusWallUSixthBaseRead K (oldUS K) =
      -C (actualKMSpinPlusB K 0 * actualKMSpinPlusB K 1 * actualKMSpinPlusB K 2) := by
  calc
    _ = actualKMSpinPlusWallVBaseRead K (oldUS K) := by
      simp only [oldUS, map_sub, map_mul, actualKMSpinPlusWallUSixthBaseRead_sigma,
        actualKMSpinPlusWallUSixthBaseRead_Z_same]
    _ = _ := actualKMSpinPlusWallVBaseRead_S K

#print axioms actualKMSpinPlusWallUSixthBaseRead_P
#print axioms actualKMSpinPlusWallUSixthBaseRead_Q
#print axioms actualKMSpinPlusWallUSixthBaseRead_S
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
