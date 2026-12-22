import HigherReconstruction.DiagonalBRTVCWOmegaCupUnsignedLinear31
import HigherReconstruction.DiagonalBRTVCWOmegaCupInternalTensor31
import HigherReconstruction.DiagonalBRTVCWOmegaCupInternalSigns31

/-! Actual signed internal Leibniz on a single normalized tensor cut,
using the two literal adjacent input rows and a fixed intermediate
cochain index. The middle term cancels before any arity sum.
The identification with bounded internal rows requires natural
transport along the original cochain-index equalities. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open GenericRaw (RowAt eps)
open BoundedInternal (internalSign)
open BoundedExterior (exteriorSign)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {M M' N N' P P' : Coh R} {p m t uₒ : ℕ}

def cupRowInternal31 (q : ℤ) (dM : M.M →ₗ[R] M'.M) (dN : N.M →ₗ[R] N'.M)
    (f : RowAt k M N p t) (f' : RowAt k M' N' p t) : RowAt k M N' p t :=
  eps k t • ((atStage k (M:=N) (N:=N') t dN).comp f) -
    internalSign k q p • (f'.comp (atStage k (M:=M) (N:=M') p dM))

theorem cupRow_internal_leibniz31 (r s : ℤ)
    (dM : M.M →ₗ[R] M'.M) (dN : N.M →ₗ[R] N'.M) (dP : P.M →ₗ[R] P'.M)
    (f : RowAt k M N p t) (f' : RowAt k M' N' p t)
    (g : RowAt k N P m uₒ) (g' : RowAt k N' P' m uₒ) :
    cupRowInternal31 k (r+s) dM dP (cupRow31 k r s f g) (cupRow31 k r s f' g') =
      cupRow31 k r (s+1) f (cupRowInternal31 k s dN dP g g') +
        exteriorSign k s • cupRow31 k (r+1) s (cupRowInternal31 k r dM dN f f') g' := by
  have ht : eps k (t+uₒ) * exteriorSign k ((m : ℤ)*r+(t : ℤ)*s) =
      exteriorSign k ((m : ℤ)*r+(t : ℤ)*(s+1)) * eps k uₒ :=
    cupSign_internal_target31 k r s m t uₒ
  have hm : exteriorSign k ((m : ℤ)*r+(t : ℤ)*(s+1)) * internalSign k s m =
      exteriorSign k s * exteriorSign k ((m : ℤ)*(r+1)+(t : ℤ)*s) * eps k t :=
    cupSign_internal_middle31 k r s m t
  have hs : internalSign k (r+s) (p+m) * exteriorSign k ((m : ℤ)*r+(t : ℤ)*s) =
      exteriorSign k s * exteriorSign k ((m : ℤ)*(r+1)+(t : ℤ)*s) * internalSign k r p :=
    (mul_comm _ _).trans (cupSign_internal_source31 k r s p m t)
  simp only [cupRowInternal31,cupRow_unsigned_read31,LinearMap.comp_smul,LinearMap.smul_comp,
    unsignedCup_sub_right31,unsignedCup_sub_left31,unsignedCup_smul_right31,unsignedCup_smul_left31,
    unsignedCup_native_post31,unsignedCup_native_pre31,unsignedCup_native_middle31,
    smul_sub,smul_smul,← mul_assoc,ht,hm,hs] <;> abel

#print axioms cupRowInternal31
#print axioms cupRow_internal_leibniz31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
