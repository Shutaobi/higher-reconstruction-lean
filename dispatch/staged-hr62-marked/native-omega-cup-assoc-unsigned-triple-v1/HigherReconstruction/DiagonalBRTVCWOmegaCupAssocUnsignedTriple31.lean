import HigherReconstruction.DiagonalBRTVCWOmegaCupAssocPrefixLength31
import HigherReconstruction.DiagonalBRTVCWOmegaCupPrefixOrdinary31
import HigherReconstruction.DiagonalBRTVCWOmegaCupRawTransitions31

/-! Both literal parenthesizations have the same ordered tensor
reading. Arithmetic transports act only on the recorded length:
the three operations are P_(m+l) f, P_(t+l) g, P_(t+u) h. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open GenericRaw (RowAt)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {M N P Q : Coh R} {p m l t uₒ v : ℕ}

private theorem tripleMidOne31 (t m l : ℕ) : t+(m+l) = m+(t+l) := by omega
private theorem tripleMidTwo31 (uₒ t l : ℕ) : uₒ+(t+l) = l+(t+uₒ) := by omega
private theorem tripleOut31 (v t uₒ : ℕ) : v+(t+uₒ) = t+(uₒ+v) := by omega

def unsignedCupTripleRead31 (f : RowAt k M N p t) (g : RowAt k N P m uₒ) (h : RowAt k P Q l v)
    (x : stage k M (p+(m+l))) : stage k Q (t+(uₒ+v)) :=
  arityCast31 k Q (tripleOut31 v t uₒ) (prefixRow31 k h (t+uₒ)
    (arityCast31 k P (tripleMidTwo31 uₒ t l) (prefixRow31 k g (t+l)
      (arityCast31 k N (tripleMidOne31 t m l) (prefixRow31 k f (m+l) x)))))

theorem unsignedCup_triple_left31 (f : RowAt k M N p t) (g : RowAt k N P m uₒ)
    (h : RowAt k P Q l v) (x : stage k M (p+(m+l))) :
    arityCast31 k Q (Nat.add_assoc t uₒ v)
      (unsignedCupRow31 k (unsignedCupRow31 k f g) h
        (arityCast31 k M (Nat.add_assoc p m l).symm x)) = unsignedCupTripleRead31 k f g h x := by
  simp only [unsignedCupRow31,unsignedCupTripleRead31,prefixRow_comp31,prefixRow_arityCast31,
    prefixRow_iterates31,LinearMap.comp_apply,arityCast_trans_apply31,arityCast_self_apply31]

theorem unsignedCup_triple_right31 (f : RowAt k M N p t) (g : RowAt k N P m uₒ)
    (h : RowAt k P Q l v) (x : stage k M (p+(m+l))) :
    unsignedCupRow31 k f (unsignedCupRow31 k g h) x = unsignedCupTripleRead31 k f g h x := by
  simp only [unsignedCupRow31,unsignedCupTripleRead31,prefixRow_comp31,prefixRow_arityCast31,
    prefixRow_iterates31,LinearMap.comp_apply]
  rw [prefixRow_length_read31 k g (Nat.add_comm t l),prefixRow_length_read31 k h (Nat.add_comm t uₒ)]
  simp only [arityCast_trans_apply31]

#print axioms unsignedCupTripleRead31
#print axioms unsignedCup_triple_left31
#print axioms unsignedCup_triple_right31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
