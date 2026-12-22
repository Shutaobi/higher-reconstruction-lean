import HigherReconstruction.DiagonalBRTVQuotient

/-! The original finite-variable local hypersurface fibre meets
the base-ring conditions of the finite Chen–Keller–Wang–Wang theorem.
The included coefficient field is the actual algebra map. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open MvPowerSeries FormalDiagonalHessian
universe u v w
variable {k : Type u} [Field k] {I : Type v} [Fintype I]
variable {R : Type w} [CommRing R] [Algebra k R] [IsLocalRing R] {F : P k I}

theorem fibre_CW93_base31 (s : Fibre k R F) :
    IsNoetherianRing R ∧ Function.Injective (algebraMap k R) := by
  refine ⟨s.noetherian, (injective_iff_map_eq_zero (algebraMap k R)).2 ?_⟩
  intro a ha
  by_contra hn
  have h : (1 : R) = 0 := calc
    _ = algebraMap k R (a*a⁻¹) := by rw [mul_inv_cancel₀ hn, map_one]
    _ = 0 := by rw [map_mul,ha,zero_mul]
  exact one_ne_zero h

#print axioms fibre_CW93_base31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
