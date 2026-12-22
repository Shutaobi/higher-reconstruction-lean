import HigherReconstruction.HHBarCharPolyJetIncludedProductUnit31
import HigherReconstruction.HHBarCharPolyJetMixedUnitEqualizer31

/-! The existing reduced-to-full jet inclusion intertwines the actual
Yoneda left-multiplication families, without changing either Bool label.
This is a graded comparison of the original maps, not a dg module map. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.Omission

open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
  CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalWeights DiagonalCurved
  DiagonalRect DiagonalExterior ExteriorFiniteBasis DiagonalMixed DiagonalScalar DiagonalTower
  DiagonalOrdinary DiagonalRegularCoefficients
open HigherReconstruction.Characteristic.DiagonalBar.Prism

universe u v
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b : I → P k I} {T : Finset I}

theorem literalPolyJetInclude_leftMulFamily31 (M : Omission T b) (i j a : Bool) (J : ℕ)
    (n p : ℤ) (x : M.literalPolyJetHomTerm31 T (Finset.Subset.refl T) i j J (n + 0)) :
    (M.literalPolyJetIncludePTerm31 a j J (n + p)).comp
        (M.literalPolyJetLeftMulFamily31 T (Finset.Subset.refl T) i j J n x a p) =
      (M.literalPolyJetLeftMulFamily31 (∅ : Finset I) (Finset.empty_subset T) i j J n
          (M.literalPolyJetIncludePTerm31 i j J (n + 0) x) a p).comp
        (M.literalPolyJetIncludePTerm31 a i J p) := by
  apply LinearMap.ext
  intro z
  let e : (n + 0) + p = n + p := by rw [add_zero]
  exact M.literalPolyJetIncluded_product31 a i j J e x z

/-- Evaluating at the selected object unit agrees on the same named
source/target labels, with no choice of a different representing coefficient. -/
theorem literalPolyJetInclude_leftMulUnitRead31 (M : Omission T b) (i j : Bool) (J : ℕ)
    (n : ℤ) (x : M.literalPolyJetHomTerm31 T (Finset.Subset.refl T) i j J (n + 0)) :
    M.literalPolyJetIncludePTerm31 i j J (n + 0)
        (M.literalPolyJetLeftMulFamily31 T (Finset.Subset.refl T) i j J n x i 0
          (M.literalPolyJetUnit31 T (Finset.Subset.refl T) i J)) =
      M.literalPolyJetLeftMulFamily31 (∅ : Finset I) (Finset.empty_subset T) i j J n
        (M.literalPolyJetIncludePTerm31 i j J (n + 0) x) i 0
        (M.literalPolyJetUnit31 (∅ : Finset I) (Finset.empty_subset T) i J) := by
  let f := M.literalPolyJetIncludePTerm31 i j J (n + 0)
  have h₀ := M.literalPolyJetLeftMul_at_unit31 T (Finset.Subset.refl T) i j J n x
  have h₁ := M.literalPolyJetLeftMul_at_unit31 (∅ : Finset I) (Finset.empty_subset T) i j J n (f x)
  exact (congrArg (fun y : M.literalPolyJetHomTerm31 T (Finset.Subset.refl T) i j J (n + 0) => f y)
    h₀).trans h₁.symm

#print axioms literalPolyJetInclude_leftMulFamily31
#print axioms literalPolyJetInclude_leftMulUnitRead31
end HigherReconstruction.Characteristic.K.Axis.Omission
