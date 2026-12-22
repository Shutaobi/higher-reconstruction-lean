import HigherReconstruction.DiagonalBRTVCWOmegaCupSigns31

/-! The two real signs of the three-factor exterior-tensor cut
agree beyond a fixed arity or stage. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open BoundedExterior (exteriorSign)
universe u
variable (k : Type u) [Field k]

theorem cupTripleSign31 (r s q : ℤ) (m l t uₒ : ℕ) :
    exteriorSign k ((m : ℤ)*r+(t : ℤ)*s) *
      exteriorSign k ((l : ℤ)*(r+s)+((t+uₒ : ℕ) : ℤ)*q) =
    exteriorSign k ((l : ℤ)*s+(uₒ : ℤ)*q) *
      exteriorSign k (((m+l : ℕ) : ℤ)*r+(t : ℤ)*(s+q)) := by
  simp only [← cupExteriorSign_add31]
  apply congrArg (exteriorSign k)
  simp only [Nat.cast_add]
  ring

#print axioms cupTripleSign31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
