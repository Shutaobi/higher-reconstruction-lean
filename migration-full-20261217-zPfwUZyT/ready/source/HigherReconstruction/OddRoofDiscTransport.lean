import HigherReconstruction.OddRoofDiscVector
import HigherReconstruction.OddRoofDiscExpansion
/-! Full Smith potential transport, including the zero claims off the
unit. This works for an arbitrary transfer with a specified unit and
axis relation; next it is instantiated at the actual exterior matrix. -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.BarTriangular HigherReconstruction.BarVariation
  HigherReconstruction.HHBarMap HigherReconstruction.Characteristic.Unfold
set_option maxHeartbeats 800000

namespace DiscChart
variable {k I J : Type*} [Field k]

open HigherReconstruction.Characteristic.K.HExt
open MvPowerSeries
variable {A B : Type*} [Fintype I] [DecidableEq I]

theorem disc_output (m : List A → Letters k A) (θ : I → Letters k A) (w : A)
    (h : MvPowerSeries I k) :
    (Smith.disc m θ w = h ∧ ∀ b ≠ w, Smith.disc m θ b = 0) ↔
      ∀ α, vec m θ α = coeff α h • Finsupp.single w 1 := by
  classical
  constructor
  · rintro ⟨hw,hz⟩ α
    ext b
    rw [vec_eval,Finsupp.smul_apply]
    by_cases e : b = w
    · rw [e,hw,Finsupp.single_eq_same,smul_eq_mul,mul_one]
    · rw [hz b e,map_zero,Finsupp.single_eq_of_ne e,smul_zero]
  · intro e
    constructor
    · apply MvPowerSeries.ext
      intro α
      rw [← vec_eval,e,Finsupp.smul_apply,Finsupp.single_eq_same,smul_eq_mul,mul_one]
    · intro b hb
      apply MvPowerSeries.ext
      intro α
      rw [← vec_eval,e,Finsupp.smul_apply,Finsupp.single_eq_of_ne hb,smul_zero,map_zero]

theorem disc_transfer [Fintype J] (u : Letters k A ≃ₗ[k] Letters k B)
    (D : I → J → k) (m : List B → Letters k B) (θ : I → Letters k A) (η : J → Letters k B)
    (a : A) (b : B) (h : MvPowerSeries J k)
    (e : u (Finsupp.single a 1) = Finsupp.single b 1)
    (f : ∀ i, u (θ i) = mix D η i)
    (p : Smith.disc m η b = h ∧ ∀ z ≠ b, Smith.disc m η z = 0) :
    Smith.disc (Unary.Taylor.transfer u m) θ a = pull D h ∧
      ∀ z ≠ a, Smith.disc (Unary.Taylor.transfer u m) θ z = 0 := by
  rw [disc_output]
  intro α
  apply u.injective
  rw [vec_transfer,map_smul,e,funext f]
  apply (disc_output m (mix D η) b (pull D h)).mp _ α
  constructor
  · rw [disc_input,p.1]
  · intro z hz
    rw [disc_input,p.2 z hz,map_zero]

#print axioms disc_output
#print axioms disc_transfer
end DiscChart
end HigherReconstruction.OddRoof
