import HigherReconstruction.LaurentEvaluateOne
import HigherReconstruction.DiagonalTargetPoint
import HigherReconstruction.DiagonalExteriorOperators
import HigherReconstruction.DiagonalBRTVObjects

/-! Coefficient change before evaluating the original finite folded
matrix. The actual Laurent slot is preserved. Evaluation at one is
used only for the parity matrix read, not on the integer-graded
endomorphism algebra or on a separate period of that algebra. -/
noncomputable section
namespace HigherReconstruction.LaurentEvaluateOne
open FormalDiagonalHessian
universe u v
variable {A : Type u} {B : Type v} [CommRing A] [CommRing B]

def coefficientLaurent21 (g : A →+* B) : Periodic A →+* Periodic B :=
  AddMonoidAlgebra.mapRangeRingHom ℤ g

theorem coefficientLaurent_single21 (g : A →+* B) (n : ℤ) (a : A) :
    coefficientLaurent21 g (AddMonoidAlgebra.single n a) =
      AddMonoidAlgebra.single n (g a) :=
  AddMonoidAlgebra.mapRangeRingHom_single _ _ _

theorem coefficientLaurent_evalOne21 (g : A →+* B) (z : Periodic A) :
    evalOne B (coefficientLaurent21 g z) = g (evalOne A z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | single n a => rw [coefficientLaurent_single21, evalOne_single, evalOne_single]

#print axioms coefficientLaurent_single21
#print axioms coefficientLaurent_evalOne21
end HigherReconstruction.LaurentEvaluateOne

namespace HigherReconstruction.DiagonalOrdinary
open MvPowerSeries FormalDiagonalHessian LaurentEvaluateOne
  DiagonalPoint DiagonalMixed DiagonalTower DiagonalExterior ExteriorFiniteBasis
open PointRecovery
universe u v w
variable {k : Type u} {l : Type v} {I : Type w} [Field k] [Field l] [Fintype I]

theorem pointSplits_coefficient21 (g : P k I →+* P l I)
    (hX : ∀ i : I, g (X i) = X i) {F : P k I} {b : I → P k I}
    (hb : Splits F b) : Splits (g F) (fun i => g (b i)) := by
  change (∑ i, X i * b i) = F at hb
  change (∑ i, X i * g (b i)) = g F
  simpa only [map_sum, map_mul, hX] using congrArg g hb

theorem pointD_coefficient21 (g : P k I →+* P l I)
    (hX : ∀ i : I, g (X i) = X i) (b : I → P k I) :
    changeRing I (coefficientLaurent21 g) (D b) = D (fun i => g (b i)) := by
  unfold D
  rw [change_factorization]
  simp only [coefficientLaurent_single21, hX]

theorem pointFold_D_entry21 {F : P k I} {b : I → P k I} (hb : Splits F b)
    (i j : Leg I) :
    (Morita.Z2.fold (PointRecovery.point hb)).D i j =
      evalOne (P k I) (coeffs (D b) i j) := rfl

theorem pointFold_D_coefficient21 (g : P k I →+* P l I)
    (hX : ∀ i : I, g (X i) = X i) {F : P k I} {b : I → P k I}
    (hb : Splits F b) (i j : Leg I) :
    (Morita.Z2.fold (PointRecovery.point (pointSplits_coefficient21 g hX hb))).D i j =
      g ((Morita.Z2.fold (PointRecovery.point hb)).D i j) := by
  rw [pointFold_D_entry21, pointFold_D_entry21, ← pointD_coefficient21 g hX b,
    change_coeffs, coefficientLaurent_evalOne21]

#print axioms pointSplits_coefficient21
#print axioms pointD_coefficient21
#print axioms pointFold_D_entry21
#print axioms pointFold_D_coefficient21
end HigherReconstruction.DiagonalOrdinary
end
