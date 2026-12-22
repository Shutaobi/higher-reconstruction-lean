import HigherReconstruction.OddRoofDiscPotential
import HigherReconstruction.HHBarCharHExtPolarContact
import HigherReconstruction.HHBarCharHExtPolarOrder
/-! Lower-order filtration and contact after undoing the exact
normalization. This does not turn a Hochschild path into a polyvector
path; that is a separate parity/formality step. -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 800000

namespace Taylor
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
namespace Prism
open Characteristic
open Twist (Fn boundary)
open scoped TensorProduct
namespace LaurentRoof
variable {J : Type*} [Fintype J] [DecidableEq J] [CharZero k]
variable (L : Unary.Strict (evenWeights k I) (evenWeights k J))


open DiscChart MvPowerSeries

theorem normalized_order {n : ℕ} {h : MvPowerSeries J k}
    (hx : h ∈ IsLocalRing.maximalIdeal (MvPowerSeries J k) ^ n) :
    normalized L h ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k) ^ n := by
  rw [normalized,Algebra.smul_def]
  refine Ideal.mul_mem_left _ _ (Polar.map_order (changeVars (evenGL L)).toRingEquiv.toRingHom ?_ hx)
  intro j
  change constantCoeff (changeVars (evenGL L) (MvPowerSeries.X j)) = 0
  rw [changeVars_X,map_sum]
  refine Finset.sum_eq_zero ?_
  intro i _
  rw [smul_eq_C_mul,map_mul,constantCoeff_X,mul_zero]

theorem normalized_contact (h : MvPowerSeries J k) : Polar.Contact (normalized L h) h := by
  refine ⟨(changeVars (evenGL L)).symm,algebraMap k (MvPowerSeries J k) ((evenScalar L)⁻¹).val,
    ((evenScalar L)⁻¹).isUnit.map _,?_⟩
  rw [normalized,map_smul,AlgEquiv.symm_apply_apply,Algebra.smul_def]

theorem normalized_contact_iff {f : MvPowerSeries I k} {h : MvPowerSeries J k} :
    Polar.Contact f (normalized L h) ↔ Polar.Contact f h :=
  ⟨fun q => q.trans (normalized_contact L h),
    fun q => q.trans (normalized_contact L h).symm⟩

theorem around_contact {f : MvPowerSeries I k} {h : MvPowerSeries J k}
    (v : MvPowerSeries I k ≃ₐ[k] MvPowerSeries I k) (u : (MvPowerSeries I k)ˣ)
    (e : v (normalized L h) * u.val = f) :
    Polar.Contact f h := by
  apply (normalized_contact_iff L).mp
  apply Polar.Contact.symm
  refine ⟨v,↑u⁻¹,(u⁻¹).isUnit,?_⟩
  rw [← e,mul_comm (↑u⁻¹ : MvPowerSeries I k),mul_assoc,Units.mul_inv, mul_one]

#print axioms normalized_order
#print axioms normalized_contact
#print axioms normalized_contact_iff
#print axioms around_contact
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
