import HigherReconstruction.DiagonalBRTVCWOmegaCupRawTransitions31
import HigherReconstruction.DiagonalBRTVCWOmegaCupRowLinear31

/-! Linearity of the actual unsigned tensor cut in each of its two
rows. This is specifically the cut underlying its known Koszul sign;
no passage to an unrelated tensor multiplication. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open GenericRaw (RowAt)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {M N P : Coh R} {p m t uₒ : ℕ}

theorem unsignedCup_add_left31 (f f' : RowAt k M N p t) (g : RowAt k N P m uₒ) :
    unsignedCupRow31 k (f+f') g = unsignedCupRow31 k f g + unsignedCupRow31 k f' g := by
  simp only [unsignedCupRow31,prefixRow_add31,LinearMap.comp_add]

theorem unsignedCup_add_right31 (f : RowAt k M N p t) (g g' : RowAt k N P m uₒ) :
    unsignedCupRow31 k f (g+g') = unsignedCupRow31 k f g + unsignedCupRow31 k f g' := by
  simp only [unsignedCupRow31,prefixRow_add31,LinearMap.add_comp,LinearMap.comp_add]

theorem unsignedCup_smul_left31 (c : k) (f : RowAt k M N p t) (g : RowAt k N P m uₒ) :
    unsignedCupRow31 k (c • f) g = c • unsignedCupRow31 k f g := by
  simp only [unsignedCupRow31,prefixRow_smul31,LinearMap.comp_smul]

theorem unsignedCup_smul_right31 (c : k) (f : RowAt k M N p t) (g : RowAt k N P m uₒ) :
    unsignedCupRow31 k f (c • g) = c • unsignedCupRow31 k f g := by
  simp only [unsignedCupRow31,prefixRow_smul31,LinearMap.smul_comp,LinearMap.comp_smul]

theorem unsignedCup_sub_left31 (f f' : RowAt k M N p t) (g : RowAt k N P m uₒ) :
    unsignedCupRow31 k (f-f') g = unsignedCupRow31 k f g - unsignedCupRow31 k f' g := by
  calc
    _ = unsignedCupRow31 k (f + (-1 : k) • f') g := by rw [neg_one_smul,sub_eq_add_neg]
    _ = _ := by rw [unsignedCup_add_left31,unsignedCup_smul_left31,neg_one_smul,sub_eq_add_neg]

theorem unsignedCup_sub_right31 (f : RowAt k M N p t) (g g' : RowAt k N P m uₒ) :
    unsignedCupRow31 k f (g-g') = unsignedCupRow31 k f g - unsignedCupRow31 k f g' := by
  calc
    _ = unsignedCupRow31 k f (g + (-1 : k) • g') := by rw [neg_one_smul,sub_eq_add_neg]
    _ = _ := by rw [unsignedCup_add_right31,unsignedCup_smul_right31,neg_one_smul,sub_eq_add_neg]

#print axioms unsignedCup_add_left31
#print axioms unsignedCup_add_right31
#print axioms unsignedCup_smul_left31
#print axioms unsignedCup_smul_right31
#print axioms unsignedCup_sub_left31
#print axioms unsignedCup_sub_right31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
