import HigherReconstruction.DiagonalBRTVCWOmegaCupExteriorUnsignedFactor31
import HigherReconstruction.DiagonalBRTVCWOmegaCupExteriorPrefix31

/-! Actual unsigned outer Leibniz on an unrestricted cut, with
exact signs from shifting the two original cofaces through their
literal prefixes. Cochain signs are added in a separate leaf. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open GenericRaw (RowAt insert eps)
open GenericTensorDescend (coface)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {M N P : Coh R} {p m t uₒ : ℕ}

theorem unsignedCup_coface31 (f : RowAt k M N p t) (g : RowAt k N P m uₒ)
    (a : R) (x : stage k M (p+m)) :
    coface k R M (p+m) (t+uₒ) (unsignedCupRow31 k f g) (insert k M (p+m) a x) =
      eps k m • unsignedCupRow31 k (coface k R M p t f) g
        (arityCast31 k M (prefixAritySwap31 p m).symm (insert k M (p+m) a x)) +
      eps k t • unsignedCupRow31 k f (coface k R N m uₒ g) (insert k M (p+m) a x) := by
  rw [unsignedCup_coface_factor31]
  simp only [prefixRow_coface31,LinearMap.smul_apply,LinearMap.comp_apply,map_smul,unsignedCupRow31]
  rw [coface_middle_rebase31,prefixRow_insert31]

#print axioms unsignedCup_coface31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
