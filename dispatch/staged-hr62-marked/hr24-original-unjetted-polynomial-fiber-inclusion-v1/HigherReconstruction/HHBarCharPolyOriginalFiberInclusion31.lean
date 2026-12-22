import HigherReconstruction.HHBarCharPolyQuasi

/-! Evaluation from the original unquotiented polynomial Hom complexes
to their actual field fibres. The two endpoint times are the prescribed
time i a and time j a of one parameter a. No principal-jet quotient
or arbitrary pair of evaluation parameters is used. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.Omission

open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
  CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalWeights DiagonalCurved
  DiagonalRect DiagonalExterior ExteriorFiniteBasis DiagonalMixed DiagonalScalar DiagonalTower
  DiagonalOrdinary DiagonalRegularCoefficients
open Polys

universe u v
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b : I → P k I} {T : Finset I}

/-- Evaluation on the actual reduced polynomial Hom term. -/
def reducedPolyFiberEval31 (M : Omission T b) (i j : Bool) (a : k) (n : ℤ) :
    (M.reducedP i j).X n →ₛₗ[_root_.Polynomial.evalRingHom a]
      (M.reduced (time i a) (time j a)).X n where
  toFun x := ⟨x.val a, x.property.2 a⟩
  map_add' _ _ := rfl
  map_smul' c x := Subtype.ext (Polys.scalar c x.val a)

/-- Evaluation on the actual full polynomial Hom term, retaining its
weight proof and forgetting only the already empty omission condition. -/
def fullPolyFiberEval31 (M : Omission T b) (i j : Bool) (a : k) (n : ℤ) :
    (M.fullP i j).X n →ₛₗ[_root_.Polynomial.evalRingHom a]
      (M.full (time i a) (time j a)).X n where
  toFun x := ⟨x.val a, (x.property.2 a).1⟩
  map_add' _ _ := rfl
  map_smul' c x := Subtype.ext (Polys.scalar c x.val a)

theorem reducedPolyFiberEval_comm31 (M : Omission T b) (i j : Bool) (a : k) (n : ℤ)
    (x : (M.reducedP i j).X n) :
    M.reducedPolyFiberEval31 i j a (n + 1) ((M.reducedP i j).d n x) =
      (M.reduced (time i a) (time j a)).d n (M.reducedPolyFiberEval31 i j a n x) := by
  apply Subtype.ext
  change M.polyD i j x.val a = M.df (time i a) (time j a) (x.val a)
  exact M.polyD_apply i j (z := x.val) a

theorem fullPolyFiberEval_comm31 (M : Omission T b) (i j : Bool) (a : k) (n : ℤ)
    (x : (M.fullP i j).X n) :
    M.fullPolyFiberEval31 i j a (n + 1) ((M.fullP i j).d n x) =
      (M.full (time i a) (time j a)).d n (M.fullPolyFiberEval31 i j a n x) := by
  apply Subtype.ext
  change M.polyD i j x.val a = M.df (time i a) (time j a) (x.val a)
  exact M.polyD_apply i j (z := x.val) a

/-- The two horizontal maps are exactly the original polynomial and
field-fibre inclusions, on the same Bool labels and representatives. -/
theorem polyFiberEval_inclusion31 (M : Omission T b) (i j : Bool) (a : k) (n : ℤ)
    (x : (M.reducedP i j).X n) :
    M.fullPolyFiberEval31 i j a n ((M.includeP i j).app n x) =
      (M.inclusion (time i a) (time j a)).app n (M.reducedPolyFiberEval31 i j a n x) := by
  apply Subtype.ext
  rfl

#print axioms reducedPolyFiberEval31
#print axioms fullPolyFiberEval31
#print axioms reducedPolyFiberEval_comm31
#print axioms fullPolyFiberEval_comm31
#print axioms polyFiberEval_inclusion31
end HigherReconstruction.Characteristic.K.Axis.Omission
