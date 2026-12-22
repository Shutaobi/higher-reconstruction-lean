import HigherReconstruction.DiagonalBRTVFibreCoextendNativeGoodShiftCochain31
import HigherReconstruction.DiagonalBRTVFibreCoextendNativeFiniteAmbientSupport31

/-! Support of the actual good shift. The degree-zero term is not
replaced. The upper bound is inherited at index j+1 of the same
quotient Hom, so no extra exactness or injectivity is required here. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian DiagonalTower
universe u

variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I}
local notation "S" => P k I

theorem actualFibreQuotientHomGoodShiftCochain_negative31 (s : Fibre k R F)
    (J : Cochain.{u,u} S) (j : ℕ) :
    Subsingleton ((actualFibreQuotientHomGoodShiftCochain31 s J).X (Int.negSucc j)) := by
  rw [actualFibreQuotientHomGoodShiftCochain_X_neg31 s J j]
  exact FiniteQuotient.ExtTest.actualInjectiveTowerZeroObject_subsingleton31 R

theorem actualFibreQuotientHomGoodShiftFiniteAmbient_above31 [Fintype I]
    (s : Fibre k R F) (a : Affine F) (d j : ℕ) (hcard : Fintype.card I ≤ d+1)
    (hj : d < j) :
    Subsingleton ((actualFibreQuotientHomGoodShiftCochain31 s
      (actualAmbientFiniteSelfInjectiveCochain31 a)).X (Int.ofNat j)) := by
  cases j with
  | zero => exact (Nat.not_lt_zero _ hj).elim
  | succ j =>
    rw [actualFibreQuotientHomGoodShiftCochain_X_pos31 s
      (actualAmbientFiniteSelfInjectiveCochain31 a) j]
    exact actualFibreQuotientHomFiniteAmbient_above31 s a ((j+1)+1)
      (Nat.lt_of_le_of_lt hcard (Nat.succ_lt_succ hj))

#print axioms actualFibreQuotientHomGoodShiftCochain_negative31
#print axioms actualFibreQuotientHomGoodShiftFiniteAmbient_above31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
