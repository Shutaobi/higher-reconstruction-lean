import HigherReconstruction.DiagonalBRTVCWOmegaCupRowLinear31
import HigherReconstruction.DiagonalBRTVCWOmegaCupStageRebase31

/-! The actual cup row and its original bounded arity cast distribute
over the finite inner cut sum on either side. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open GenericRaw (RowAt)
open scoped BigOperators
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {M N P Q : Coh R} {p m t uₒ v : ℕ}

theorem cupRow_sum_left31 (r s : ℤ) {n : ℕ} (f : Fin n → RowAt k M N p t) (g : RowAt k N P m uₒ) :
    cupRow31 k r s (∑ j, f j) g = ∑ j, cupRow31 k r s (f j) g := by
  let F : RowAt k M N p t →ₗ[k] RowAt k M P (p+m) (t+uₒ) :=
    { toFun := fun f' => cupRow31 k r s f' g
      map_add' := fun f' g' => cupRow_add_left31 k r s f' g' g
      map_smul' := fun c f' => cupRow_smul_left31 k r s c f' g }
  exact map_sum F _ _

theorem cupRow_sum_right31 (r s : ℤ) {n : ℕ} (f : RowAt k M N p t) (g : Fin n → RowAt k N P m uₒ) :
    cupRow31 k r s f (∑ j, g j) = ∑ j, cupRow31 k r s f (g j) := by
  let F : RowAt k N P m uₒ →ₗ[k] RowAt k M P (p+m) (t+uₒ) :=
    { toFun := fun g' => cupRow31 k r s f g'
      map_add' := fun f' g' => cupRow_add_right31 k r s f f' g'
      map_smul' := fun c g' => cupRow_smul_right31 k r s c f g' }
  exact map_sum F _ _

theorem cupRow_post_sum31 {n : ℕ} (u : RowAt k P Q t v) (f : Fin n → RowAt k M P p t) :
    u.comp (∑ j, f j) = ∑ j, u.comp (f j) := by
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply,LinearMap.sum_apply,map_sum]

#print axioms cupRow_sum_left31
#print axioms cupRow_sum_right31
#print axioms cupRow_post_sum31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
