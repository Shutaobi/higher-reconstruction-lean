import HigherReconstruction.DiagonalBRTVCWOmegaCupPrefixTransport31

/-! Evaluation of the same actual stage cast and prefix on a first
inserted letter after the mandatory arity rebase. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open GenericRaw (RowAt prepend prepend_pure insert)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {M N : Coh R} {p t p' t' : ℕ}

theorem arityCast_trans_apply31 (M : Coh R) {a b c : ℕ}
    (e : a = b) (f : b = c) (x : stage k M a) :
    arityCast31 k M f (arityCast31 k M e x) = arityCast31 k M (e.trans f) x := by
  cases e
  cases f
  rfl

theorem arityCast_symm_apply31 (M : Coh R) {a b : ℕ}
    (e : a = b) (x : stage k M a) :
    arityCast31 k M e.symm (arityCast31 k M e x) = x := by
  cases e
  rfl

theorem rowCast_eval31 (hp : p = p') (ht : t = t') (f : RowAt k M N p t)
    (x : stage k M p') :
    arityCast31 k N ht (f (arityCast31 k M hp.symm x)) =
      (cast (congrArg₂ (RowAt k M N) hp ht) f) x := by
  cases hp
  cases ht
  rfl

theorem prefixRow_prepend_read31 (f : RowAt k M N p t) (n : ℕ)
    (a : R) (x : stage k M (p+n)) :
    prefixRow31 k (prepend k p t f) n
      (arityCast31 k M (prefixAritySwap31 p n).symm (insert k M (p+n) a x)) =
    arityCast31 k N (prefixAritySwap31 t n).symm
      (insert k N (t+n) a (prefixRow31 k f n x)) := by
  have h := rowCast_eval31 k (prefixAritySwap31 p n) (prefixAritySwap31 t n)
    (prefixRow31 k (prepend k p t f) n) (insert k M (p+n) a x)
  rw [prefixRow_prepend_comm31 k f n,prepend_pure] at h
  have h' := congrArg (arityCast31 k N (prefixAritySwap31 t n).symm) h
  rw [arityCast_symm_apply31] at h'
  exact h'

#print axioms arityCast_trans_apply31
#print axioms arityCast_symm_apply31
#print axioms rowCast_eval31
#print axioms prefixRow_prepend_read31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
