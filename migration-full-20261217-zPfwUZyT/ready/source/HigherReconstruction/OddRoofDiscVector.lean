import HigherReconstruction.OddRoofGraphComponents
/-! All output components are kept simultaneously. The alphabet may be
infinite: finiteness is obtained at each multi-index, not by truncating. -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.BarTriangular HigherReconstruction.BarVariation
  HigherReconstruction.HHBarMap HigherReconstruction.Characteristic.Unfold
set_option maxHeartbeats 800000

namespace DiscChart
variable {k I J : Type*} [Field k]

open HigherReconstruction.Characteristic.K.HExt
open MvPowerSeries
variable {A B : Type*}

theorem diagonal_inputs (u : Letters k A ≃ₗ[k] Letters k B) (θ : I → Letters k A)
    (w : List I) :
    diagonal u.toLinearMap (Smith.inputs θ w) = Smith.inputs (fun i => u (θ i)) w := by
  induction w with
  | nil => exact map_one _
  | cons i w ih =>
    change diagonal u.toLinearMap (letter (θ i) * Smith.inputs θ w) = _
    rw [map_mul,diagonal_letter,ih]
    rfl

variable [Fintype I] [DecidableEq I]

def vec (m : List A → Letters k A) (θ : I → Letters k A) (α : I →₀ ℕ) : Letters k A :=
  ∑ a : Fin α.degree → I, if α = Smith.ind a then
    taylor m (Smith.inputs θ (List.ofFn a)) else 0

theorem vec_eval (m : List A → Letters k A) (θ : I → Letters k A) (α : I →₀ ℕ) (b : A) :
    vec m θ α b = coeff α (Smith.disc m θ b) := by
  rw [coeff_apply,Smith.disc,Smith.term,map_sum,vec,Finsupp.finset_sum_apply]
  refine Finset.sum_congr rfl ?_
  intro a _
  rw [coeff_monomial]
  split <;> rfl

theorem vec_transfer (u : Letters k A ≃ₗ[k] Letters k B) (m : List B → Letters k B)
    (θ : I → Letters k A) (α : I →₀ ℕ) :
    u (vec (Unary.Taylor.transfer u m) θ α) = vec m (fun i => u (θ i)) α := by
  rw [vec,vec,map_sum]
  refine Finset.sum_congr rfl ?_
  intro a _
  split
  · have e := LinearMap.congr_fun (Unary.Taylor.transfer_eval u m) (Smith.inputs θ (List.ofFn a))
    simpa only [LinearMap.comp_apply,LinearEquiv.coe_coe,AlgHom.toLinearMap_apply,
      diagonal_inputs] using e
  · exact map_zero _

#print axioms diagonal_inputs
#print axioms vec_eval
#print axioms vec_transfer
end DiscChart
end HigherReconstruction.OddRoof
