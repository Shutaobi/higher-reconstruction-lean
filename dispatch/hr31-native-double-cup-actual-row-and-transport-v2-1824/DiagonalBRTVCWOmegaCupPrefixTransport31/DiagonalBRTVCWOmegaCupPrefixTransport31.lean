import HigherReconstruction.DiagonalBRTVCWOmegaCupPrefix31

/-! The actual normalized left tensor operation preserves length
transports and commutes with any number of further left tensors.
These identities control the position of the first letter in both
Ω-transition squares of the genuine cup. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open GenericRaw (RowAt prepend insert)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {M N : Coh R} {p t p' t' : ℕ}

theorem arityCast_insert31 (M : Coh R) (h : p = p') (a : R) (x : stage k M p) :
    arityCast31 k M (congrArg Nat.succ h) (insert k M p a x) =
      insert k M p' a (arityCast31 k M h x) := by
  cases h
  rfl

theorem prepend_cast31 (hp : p = p') (ht : t = t') (f : RowAt k M N p t) :
    cast (congrArg₂ (RowAt k M N) (congrArg Nat.succ hp) (congrArg Nat.succ ht))
      (prepend k p t f) =
    prepend k p' t' (cast (congrArg₂ (RowAt k M N) hp ht) f) := by
  cases hp
  cases ht
  rfl

def prefixAritySwap31 (p : ℕ) : (n : ℕ) → (p+1)+n = (p+n)+1
  | 0 => rfl
  | n+1 => congrArg Nat.succ (prefixAritySwap31 p n)

theorem prefixRow_prepend_comm31 (f : RowAt k M N p t) (n : ℕ) :
    cast (congrArg₂ (RowAt k M N) (prefixAritySwap31 p n) (prefixAritySwap31 t n))
      (prefixRow31 k (prepend k p t f) n) =
    prepend k (p+n) (t+n) (prefixRow31 k f n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h₁ := prepend_cast31 k (M:=M) (N:=N) (prefixAritySwap31 p n) (prefixAritySwap31 t n)
      (prefixRow31 k (prepend k p t f) n)
    have h₂ := congrArg (fun z : RowAt k M N ((p+n)+1) ((t+n)+1) =>
      prepend k (M:=M) (N:=N) ((p+n)+1) ((t+n)+1) z) ih
    exact h₁.trans h₂

theorem prefixRow_cast_apply31 (hp : p = p') (ht : t = t') (f : RowAt k M N p t)
    (n : ℕ) (x : stage k M (p+n)) :
    prefixRow31 k (cast (congrArg₂ (RowAt k M N) hp ht) f) n
        (arityCast31 k M (congrArg (fun z => z+n) hp) x) =
      arityCast31 k N (congrArg (fun z => z+n) ht) (prefixRow31 k f n x) := by
  cases hp
  cases ht
  rfl

#print axioms arityCast_insert31
#print axioms prepend_cast31
#print axioms prefixRow_prepend_comm31
#print axioms prefixRow_cast_apply31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
