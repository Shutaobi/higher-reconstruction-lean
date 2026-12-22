import HigherReconstruction.DiagonalBRTVCWOmegaCupRawTransitions31
import HigherReconstruction.DiagonalBRTVCWOmegaCupSigns31
import HigherReconstruction.DiagonalBRTVCWOmegaCupRowLinear31

/-! Each side of the real Ω transition now has the actual signed
first-letter tensor equality for one genuine normalized arity cut.
This is not yet the cut-sum compatibility, because its edge
summands and native cochain-index casts are separate obligations. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open GenericRaw (RowAt prepend insert)
open BoundedExterior (exteriorSign)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {M N P : Coh R} {p m t uₒ : ℕ}

theorem cupRow_trans_first_read31 (r s : ℤ) (f : RowAt k M N p t) (g : RowAt k N P m uₒ)
    (a : R) (x : stage k M (p+m)) :
    arityCast31 k P (prefixAritySwap31 t uₒ)
      (cupRow31 k r s (exteriorSign k r • prepend k p t f) g
        (arityCast31 k M (prefixAritySwap31 p m).symm (insert k M (p+m) a x))) =
    exteriorSign k (r+s) • insert k P (t+uₒ) a (cupRow31 k r s f g x) := by
  rw [cupRow_smul_left31]
  simp only [cupRow_unsigned_read31,LinearMap.smul_apply,map_smul]
  rw [unsignedCup_trans_first_read31]
  simp only [smul_smul]
  rw [mul_comm (exteriorSign k r),cupSign_transition_first31]

theorem cupRow_trans_second_read31 (r s : ℤ) (f : RowAt k M N p t) (g : RowAt k N P m uₒ)
    (a : R) (x : stage k M (p+m)) :
    cupRow31 k r s f (exteriorSign k s • prepend k m uₒ g) (insert k M (p+m) a x) =
      exteriorSign k (r+s) • insert k P (t+uₒ) a (cupRow31 k r s f g x) := by
  rw [cupRow_smul_right31]
  simp only [cupRow_unsigned_read31,LinearMap.smul_apply,map_smul]
  rw [unsignedCup_trans_second_read31]
  simp only [smul_smul]
  rw [mul_comm (exteriorSign k s),cupSign_transition_second31]

#print axioms cupRow_trans_first_read31
#print axioms cupRow_trans_second_read31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
