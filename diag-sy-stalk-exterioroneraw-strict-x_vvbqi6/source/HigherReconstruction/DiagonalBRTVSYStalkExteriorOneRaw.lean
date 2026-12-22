import HigherReconstruction.DiagonalBRTVSYStalkOmegaScalar
import HigherReconstruction.DiagonalBRTVSYStalkClosedSmall

/-!
# Raw two-letter d₁⁰ and its two normalization laws

The exterior coface is built for every actual stage-one degree-zero row.
Its left action is the transported kernel action, not a new input.
The two scalar-unit relations follow independently.
-/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.ExteriorOne

open scoped TensorProduct
open OmegaKernel (actualActionLinear actualActionLinear_scalar)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {M N : Coh R}

abbrev Tail (M N : Coh R) := stage k M 0 →ₗ[k] stage k N 1

private def word (M : Coh R) : R →ₗ[k] stage k M 0 →ₗ[k] stage k M 1 :=
  (TensorProduct.mk k (Reduced k R) (stage k M 0)).comp
    (LinearMap.range (Algebra.linearMap k R)).mkQ

private theorem word_unit (M : Coh R) (c : k) :
    word k M (algebraMap k R c) = 0 := by
  have h : letter k (algebraMap k R c) = 0 :=
    (Submodule.Quotient.mk_eq_zero (LinearMap.range (Algebra.linearMap k R))).mpr
      (LinearMap.mem_range.mpr ⟨c, rfl⟩)
  change TensorProduct.mk k (Reduced k R) (stage k M 0) (letter k (algebraMap k R c)) = 0
  rw [h, map_zero]

private def rawAt (g : Row k M N 1) (r a : R) : Tail k M N :=
  -((actualActionLinear k R N r).comp (g.comp (word k M a))) +
    g.comp (word k M (r*a)) - (g.comp (word k M r)).comp (action k M a)

private theorem rawAt_apply (g : Row k M N 1) (r a : R) (x : stage k M 0) :
    rawAt k g r a x =
      -(actualActionLinear k R N r (g (word k M a x))) +
        g (word k M (r*a) x) - g (word k M r (action k M a x)) := rfl

/-- The actual Chen–Wang §7.1 exterior coface, curried in its two
unnormalized R letters. -/
def raw (g : Row k M N 1) : R →ₗ[k] R →ₗ[k] Tail k M N := by
  refine LinearMap.mk₂ k (rawAt k g) ?_ ?_ ?_ ?_
  · intro r s a
    apply LinearMap.ext
    intro x
    simp only [rawAt_apply, add_mul, map_add, LinearMap.add_apply]
    abel
  · intro c r a
    apply LinearMap.ext
    intro x
    have hr : (c • r)*a = c • (r*a) := by simp only [Algebra.smul_def, mul_assoc]
    simp only [rawAt_apply, hr, map_smul, LinearMap.smul_apply, smul_neg, smul_add, smul_sub]
  · intro r a b
    apply LinearMap.ext
    intro x
    simp only [rawAt_apply, mul_add, map_add, LinearMap.add_apply]
    abel
  · intro c r a
    apply LinearMap.ext
    intro x
    have hr : r*(c • a) = c • (r*a) := by
      simp only [Algebra.smul_def]
      exact mul_left_comm r (algebraMap k R c) a
    simp only [rawAt_apply, hr, map_smul, LinearMap.smul_apply, smul_neg, smul_add, smul_sub]

theorem raw_pure (g : Row k M N 1) (r a : R) (x : stage k M 0) :
    raw k g r a x =
      -(actualActionLinear k R N r (g (letter k a ⊗ₜ[k] x))) +
        g (letter k (r*a) ⊗ₜ[k] x) - g (letter k r ⊗ₜ[k] action k M a x) := rfl

theorem raw_kills_first (g : Row k M N 1) (c : k) :
    raw k g (algebraMap k R c) = 0 := by
  apply LinearMap.ext
  intro a
  apply LinearMap.ext
  intro x
  change rawAt k g (algebraMap k R c) a x = 0
  have hr : (algebraMap k R c)*a = c • a := (Algebra.smul_def c a).symm
  simp only [rawAt_apply, actualActionLinear_scalar, hr, map_smul, LinearMap.smul_apply,
    word_unit, LinearMap.zero_apply, map_zero, sub_zero, neg_add_cancel]

theorem raw_kills_second (g : Row k M N 1) (r : R) (c : k) :
    raw k g r (algebraMap k R c) = 0 := by
  apply LinearMap.ext
  intro x
  change rawAt k g r (algebraMap k R c) x = 0
  have hr : r * algebraMap k R c = c • r :=
    (mul_comm r (algebraMap k R c)).trans (Algebra.smul_def c r).symm
  have hx : action k M (algebraMap k R c) x = c • x := rfl
  simp only [rawAt_apply, hr, hx, word_unit, LinearMap.zero_apply,
    map_zero, neg_zero, zero_add, map_smul, LinearMap.smul_apply, sub_self]

#print axioms raw_pure
#print axioms raw_kills_first
#print axioms raw_kills_second

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.ExteriorOne
end
