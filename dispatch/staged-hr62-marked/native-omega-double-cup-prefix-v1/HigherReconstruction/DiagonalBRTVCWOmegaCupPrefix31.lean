import HigherReconstruction.DiagonalBRTVSYStalkGenericRaw

/-! The unsigned iterated left tensor on the actual k-linear normalized
row. This is the carrier-level part of Ω on a homogeneous CW arrow.
It preserves the *leftmost* letters after the next input is assembled;
it is not a permutation of those letters with a previous Ω output. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open GenericRaw (RowAt prepend prepend_pure insert)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {M N : Coh R} {p t : ℕ}

def prefixRow31 (f : RowAt k M N p t) : (n : ℕ) → RowAt k M N (p+n) (t+n)
  | 0 => f
  | n+1 => prepend k (p+n) (t+n) (prefixRow31 f n)

theorem prefixRow_insert31 (f : RowAt k M N p t) (n : ℕ) (r : R)
    (x : stage k M (p+n)) :
    prefixRow31 k f (n+1) (insert k M (p+n) r x) =
      insert k N (t+n) r (prefixRow31 k f n x) :=
  prepend_pure k (p+n) (t+n) (prefixRow31 k f n) r x

def arityCast31 (M : Coh R) {a b : ℕ} (e : a = b) : RowAt k M M a b := by
  cases e
  exact LinearMap.id

theorem arityCast_refl31 (M : Coh R) (a : ℕ) :
    arityCast31 k M (rfl : a = a) = LinearMap.id := rfl

#print axioms prefixRow31
#print axioms prefixRow_insert31
#print axioms arityCast_refl31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
