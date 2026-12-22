import HigherReconstruction.DiagonalBRTVNormalization

/-! The nonzero original local equation rules out zero ambient
coordinates on its actual normalized chart. Hence the d+1 equality
used by the internal length-one presentation needs no new assumption. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open FormalDiagonalHessian FormalCoordinateErasure MvPowerSeries
universe u v
variable {k I : Type u} [Field k] [Fintype I] [DecidableEq I]

theorem nonzeroEquationCardPred31 {F : P k I}
    (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) (nz : F ≠ 0) :
    Fintype.card I = (Fintype.card I - 1)+1 := by
  have hp : 0 < Fintype.card I := by
    by_contra hn
    have hz : Fintype.card I = 0 := by omega
    have hu : (Finset.univ : Finset I) = ∅ :=
      Finset.card_eq_zero.mp (Finset.card_univ.trans hz)
    have hmax : IsLocalRing.maximalIdeal (P k I) = ⊥ := by
      rw [← coordinate_max k I, hu, coordinateIdeal]
      simp only [Finset.coe_empty, Set.image_empty, Ideal.span_empty]
    have hm : F ∈ IsLocalRing.maximalIdeal (P k I) :=
      Ideal.pow_le_self (by decide : 2 ≠ 0) h
    exact nz (Ideal.mem_bot.mp (hmax ▸ hm))
  omega

namespace Source
theorem normalizedEquationCardPred31 [CharZero k] {D : Type v} [Fintype D]
    (A : Split k I D) (nz : A.potential ≠ 0) :
    Fintype.card I = (Fintype.card I - 1)+1 :=
  nonzeroEquationCardPred31 A.normalized.chart.h (A.preserves_nonzero nz)

#print axioms nonzeroEquationCardPred31
#print axioms normalizedEquationCardPred31
end Source
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
