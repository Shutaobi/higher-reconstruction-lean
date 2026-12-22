import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.Algebra.Ring.Equiv

/-! # Native central localization of a multiplicative module localization

The source ring is Mathlib's actual noncommutative `LocalizedModule S A`.
The equivalence is the existing module localization equivalence. The
only added operation proof compares the two native fraction products.
-/

namespace HigherReconstruction.CentralModuleLocalization

variable {R A B : Type*} [CommRing R] [Ring A] [Ring B] [Algebra R A] [Algebra R B]

noncomputable def nativeRingEquiv (S : Submonoid R) (f : A →ₗ[R] B) [IsLocalizedModule S f]
    (hmul : ∀ x y, f (x * y) = f x * f y) : LocalizedModule S A ≃+* B :=
  { (IsLocalizedModule.iso S f).toEquiv with
    map_add' := fun x y => (IsLocalizedModule.iso S f).map_add x y
    map_mul' := by
      intro x y
      refine LocalizedModule.induction_on₂ ?_ x y
      intro a b s t
      change IsLocalizedModule.iso S f
        (LocalizedModule.mk a s * LocalizedModule.mk b t) =
          IsLocalizedModule.iso S f (LocalizedModule.mk a s) *
            IsLocalizedModule.iso S f (LocalizedModule.mk b t)
      rw [LocalizedModule.mk_mul_mk]
      change IsLocalizedModule.mk' f (a * b) (s * t) =
        IsLocalizedModule.mk' f a s * IsLocalizedModule.mk' f b t
      exact (IsLocalizedModule.mk'_mul_mk'_of_map_mul (S := S) f hmul a b s t).symm }

theorem nativeRingEquiv_mk_one (S : Submonoid R) (f : A →ₗ[R] B) [IsLocalizedModule S f]
    (hmul : ∀ x y, f (x * y) = f x * f y) (a : A) :
    nativeRingEquiv S f hmul (LocalizedModule.mk a (1 : S)) = f a :=
  IsLocalizedModule.iso_mk_one S f a

theorem nativeRingEquiv_clear (S : Submonoid R) (f : A →ₗ[R] B) [IsLocalizedModule S f]
    (hmul : ∀ x y, f (x * y) = f x * f y) (a : A) (s : S) :
    (s : R) • nativeRingEquiv S f hmul (LocalizedModule.mk a s) = f a :=
  IsLocalizedModule.mk'_cancel' f a s

#print axioms nativeRingEquiv
#print axioms nativeRingEquiv_mk_one
#print axioms nativeRingEquiv_clear

end HigherReconstruction.CentralModuleLocalization
