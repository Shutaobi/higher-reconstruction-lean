import HigherReconstruction.DiagonalBRTVCWOmegaPositiveCupRow31

/-! Linearity of the same real normalized prefix and cup cut. Both
inputs remain arbitrary rows, not pure-tensor-only functions. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open GenericRaw (RowAt prepend)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {M N P : Coh R} {p m t uₒ : ℕ}

def prefixLinear31 (M N : Coh R) (p t : ℕ) :
    (n : ℕ) → RowAt k M N p t →ₗ[k] RowAt k M N (p+n) (t+n)
  | 0 => LinearMap.id
  | n+1 => (prepend k (p+n) (t+n)).comp (prefixLinear31 M N p t n)

theorem prefixLinear_apply31 (f : RowAt k M N p t) (n : ℕ) :
    prefixLinear31 k M N p t n f = prefixRow31 k f n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (prepend k (p+n) (t+n)) ih

theorem prefixRow_add31 (f g : RowAt k M N p t) (n : ℕ) :
    prefixRow31 k (f+g) n = prefixRow31 k f n + prefixRow31 k g n := by
  simp only [← prefixLinear_apply31,map_add]

theorem prefixRow_smul31 (f : RowAt k M N p t) (c : k) (n : ℕ) :
    prefixRow31 k (c • f) n = c • prefixRow31 k f n := by
  simp only [← prefixLinear_apply31,map_smul]

theorem cupRow_add_left31 (r s : ℤ)
    (f f' : RowAt k M N p t) (g : RowAt k N P m uₒ) :
    cupRow31 k r s (f+f') g = cupRow31 k r s f g + cupRow31 k r s f' g := by
  simp only [cupRow31,prefixRow_add31,LinearMap.comp_add,smul_add]

theorem cupRow_add_right31 (r s : ℤ)
    (f : RowAt k M N p t) (g g' : RowAt k N P m uₒ) :
    cupRow31 k r s f (g+g') = cupRow31 k r s f g + cupRow31 k r s f g' := by
  simp only [cupRow31,prefixRow_add31,LinearMap.add_comp,LinearMap.comp_add,smul_add]

theorem cupRow_smul_left31 (r s : ℤ) (c : k)
    (f : RowAt k M N p t) (g : RowAt k N P m uₒ) :
    cupRow31 k r s (c • f) g = c • cupRow31 k r s f g := by
  simp only [cupRow31,prefixRow_smul31,LinearMap.comp_smul]
  exact smul_comm _ _ _

theorem cupRow_smul_right31 (r s : ℤ) (c : k)
    (f : RowAt k M N p t) (g : RowAt k N P m uₒ) :
    cupRow31 k r s f (c • g) = c • cupRow31 k r s f g := by
  simp only [cupRow31,prefixRow_smul31,LinearMap.smul_comp,LinearMap.comp_smul]
  exact smul_comm _ _ _

#print axioms prefixLinear_apply31
#print axioms cupRow_add_left31
#print axioms cupRow_add_right31
#print axioms cupRow_smul_left31
#print axioms cupRow_smul_right31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
