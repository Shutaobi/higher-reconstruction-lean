import HigherReconstruction.DiagonalBRTVCWOmegaCupExteriorUnsignedCut31
import HigherReconstruction.DiagonalBRTVCWOmegaCupInternalSigns31
import HigherReconstruction.DiagonalBRTVCWOmegaCupUnsignedLinear31

/-! The genuine signed normalized exterior Leibniz equation at
one unrestricted cut. The source degree (r,s) and both arity
changes are the original Chen--Wang ones; no artificial cover
or chosen module action appears. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open GenericRaw (RowAt insert eps)
open GenericTensorDescend (coface)
open BoundedExterior (exteriorSign)
universe u
variable (k : Type u) [Field k]
variable {R : Type u} [CommRing R] [Algebra k R]
variable {M N P : Coh R} {p m t uₒ : ℕ}

theorem cupExterior_left_sign31 (r s : ℤ) (m t : ℕ) :
    exteriorSign k (r+s) * exteriorSign k ((m : ℤ)*r+(t : ℤ)*s) * eps k m =
      exteriorSign k s * exteriorSign k r * exteriorSign k ((m : ℤ)*(r+1)+(t : ℤ)*s) := by
  simp only [cupOmegaSign_eq31,← cupExteriorSign_add31]
  apply congrArg (exteriorSign k)
  ring

theorem cupExterior_right_sign31 (r s : ℤ) (m t : ℕ) :
    exteriorSign k (r+s) * exteriorSign k ((m : ℤ)*r+(t : ℤ)*s) * eps k t =
      exteriorSign k s * exteriorSign k (((m+1 : ℕ) : ℤ)*r+(t : ℤ)*(s+1)) := by
  simp only [cupOmegaSign_eq31,← cupExteriorSign_add31]
  apply congrArg (exteriorSign k)
  simp only [Nat.cast_succ]
  ring

theorem cupRow_exterior_leibniz31 (r s : ℤ) (f : RowAt k M N p t) (g : RowAt k N P m uₒ)
    (a : R) (x : stage k M (p+m)) :
    (exteriorSign k (r+s) • coface k R M (p+m) (t+uₒ) (cupRow31 k r s f g))
        (insert k M (p+m) a x) =
      cupRow31 k r (s+1) f (exteriorSign k s • coface k R N m uₒ g) (insert k M (p+m) a x) +
      exteriorSign k s • cupRow31 k (r+1) s (exteriorSign k r • coface k R M p t f) g
        (arityCast31 k M (prefixAritySwap31 p m).symm (insert k M (p+m) a x)) := by
  have hl : exteriorSign k (r+s) * exteriorSign k ((m : ℤ)*r+(t : ℤ)*s) * eps k m =
      exteriorSign k s * exteriorSign k ((m : ℤ)*(r+1)+(t : ℤ)*s) * exteriorSign k r :=
    (cupExterior_left_sign31 k r s m t).trans (mul_right_comm _ _ _)
  have hr : exteriorSign k (r+s) * exteriorSign k ((m : ℤ)*r+(t : ℤ)*s) * eps k t =
      exteriorSign k (((m+1 : ℕ) : ℤ)*r+(t : ℤ)*(s+1)) * exteriorSign k s :=
    (cupExterior_right_sign31 k r s m t).trans (mul_comm _ _)
  simp only [cupRow_unsigned_read31,unsignedCup_smul_right31,unsignedCup_smul_left31,map_smul,
    LinearMap.smul_apply,unsignedCup_coface31,smul_add,smul_smul,← mul_assoc,hl,hr]
  abel

#print axioms cupExterior_left_sign31
#print axioms cupExterior_right_sign31
#print axioms cupRow_exterior_leibniz31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
