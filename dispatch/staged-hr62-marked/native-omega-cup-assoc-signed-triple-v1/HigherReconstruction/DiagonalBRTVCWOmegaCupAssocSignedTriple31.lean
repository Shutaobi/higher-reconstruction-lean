import HigherReconstruction.DiagonalBRTVCWOmegaCupAssocUnsignedTriple31
import HigherReconstruction.DiagonalBRTVCWOmegaCupAssocTripleSign31
import HigherReconstruction.DiagonalBRTVCWOmegaCupUnsignedLinear31

/-! Genuine associativity at one normalized triple cut, prior to
the finite three-way arity convolution. Its only transports are the
original associative length casts. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open GenericRaw (RowAt)
open BoundedExterior (exteriorSign)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {M N P Q : Coh R} {p m l t uₒ v : ℕ}

theorem cupRow_assoc31 (r s q : ℤ) (f : RowAt k M N p t) (g : RowAt k N P m uₒ)
    (h : RowAt k P Q l v) (x : stage k M (p+(m+l))) :
    arityCast31 k Q (Nat.add_assoc t uₒ v)
      (cupRow31 k (r+s) q (cupRow31 k r s f g) h
        (arityCast31 k M (Nat.add_assoc p m l).symm x)) =
    cupRow31 k r (s+q) f (cupRow31 k s q g h) x := by
  have hsign : exteriorSign k ((l : ℤ)*(r+s)+((t+uₒ : ℕ) : ℤ)*q) *
        exteriorSign k ((m : ℤ)*r+(t : ℤ)*s) =
      exteriorSign k (((m+l : ℕ) : ℤ)*r+(t : ℤ)*(s+q)) *
        exteriorSign k ((l : ℤ)*s+(uₒ : ℤ)*q) :=
    (mul_comm _ _).trans ((cupTripleSign31 k r s q m l t uₒ).trans (mul_comm _ _))
  simp only [cupRow_unsigned_read31,unsignedCup_smul_left31,unsignedCup_smul_right31,
    LinearMap.smul_apply,map_smul,smul_smul,unsignedCup_triple_left31,unsignedCup_triple_right31,hsign]

#print axioms cupRow_assoc31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
