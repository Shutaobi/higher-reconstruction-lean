import HigherReconstruction.DiagonalBRTVCWOmegaCupPrefix31
import HigherReconstruction.DiagonalBRTVCWBoundedSingularStage

/-! One literal normalized arity cut of [g;u] ⊙ [f;t] from CW §7.1,
§8, §9. f has input arity p and homogeneous degree r; g has input
arity m and homogeneous degree s. First keep the external m letters
ahead of f's t output, then Ω^t g keeps the *first t letters of that
combined word*, not all letters belonging to f. The two Koszul signs
are (-1)^(m*r) from ⊙ and (-1)^(t*s) from the suspended Ω lift.
The casts below change only a proof of the length, never word order. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open GenericRaw (RowAt insert)
open BoundedExterior (exteriorSign)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {M N P : Coh R} {p m t uₒ : ℕ}

def cupRow31 (r s : ℤ) (f : RowAt k M N p t) (g : RowAt k N P m uₒ) :
    RowAt k M P (p+m) (t+uₒ) :=
  exteriorSign k ((m : ℤ)*r + (t : ℤ)*s) •
    (arityCast31 k P (Nat.add_comm uₒ t)).comp
      ((prefixRow31 k g t).comp
        ((arityCast31 k N (Nat.add_comm t m)).comp (prefixRow31 k f m)))

theorem cupRow_both_positive_one31 (r s : ℤ)
    (f : RowAt k M N 1 1) (g : RowAt k N P 1 1)
    (a b : R) (x : stage k M 0) :
    cupRow31 k r s f g (insert k M 1 a (insert k M 0 b x)) =
      exteriorSign k (r+s) • insert k P 1 a (g (f (insert k M 0 b x))) := by
  change exteriorSign k ((1 : ℤ)*r + (1 : ℤ)*s) •
      prefixRow31 k g 1 (prefixRow31 k f 1 (insert k M 1 a (insert k M 0 b x))) = _
  rw [prefixRow_insert31 k f 0 a, prefixRow_insert31 k g 0 a]
  have hf : prefixRow31 k f 0 = f := rfl
  have hg : prefixRow31 k g 0 = g := rfl
  simp only [one_mul,hf,hg]

#print axioms cupRow31
#print axioms cupRow_both_positive_one31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
