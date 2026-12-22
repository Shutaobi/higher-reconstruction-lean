import HigherReconstruction.HHBarCharPolyJetProduct31

/-! Coefficient-first bilinear action on the original false,false literal
jet pair, in the order required by DiagonalRight.ModuleR.act. This is only
the homogeneous action map; no right-module package is constructed. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family

open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
  CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalWeights DiagonalCurved
  DiagonalRect DiagonalExterior ExteriorFiniteBasis DiagonalMixed DiagonalScalar DiagonalTower
  DiagonalOrdinary DiagonalRegularCoefficients DiagonalEnd
open HigherReconstruction.Characteristic.DiagonalBar.Prism

universe u v
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b : I → P k I} {T S : Finset I}

/-- The two summand maps are the same literal jet product with the right
coefficient as first input; the second only changes the grading by one. -/
def originalFirstPerturbLiteralJetRightBilinear31 (M : Omission T b) (h : S ⊆ T)
    (J : ℕ) (n m p : ℤ) (e : n + m = p) :
    M.literalPolyJetHomTerm31 S h false false J m →ₗ[RelativeJetRing k J]
      ((M.literalPolyJetHomTerm31 S h false false J n ×
        M.literalPolyJetHomTerm31 S h false false J (n - 1)) →ₗ[RelativeJetRing k J]
      (M.literalPolyJetHomTerm31 S h false false J p ×
        M.literalPolyJetHomTerm31 S h false false J (p - 1))) :=
  let a₁ : M.literalPolyJetHomTerm31 S h false false J m →ₗ[RelativeJetRing k J]
      M.literalPolyJetHomTerm31 S h false false J n →ₗ[RelativeJetRing k J]
        M.literalPolyJetHomTerm31 S h false false J p :=
    (M.literalPolyJetPMul31 S h false false false J e).flip
  let a₂ : M.literalPolyJetHomTerm31 S h false false J m →ₗ[RelativeJetRing k J]
      M.literalPolyJetHomTerm31 S h false false J (n - 1) →ₗ[RelativeJetRing k J]
        M.literalPolyJetHomTerm31 S h false false J (p - 1) :=
    (M.literalPolyJetPMul31 S h false false false J
      (show (n - 1) + m = p - 1 by omega)).flip
  { toFun := fun c => (a₁ c).prodMap (a₂ c)
    map_add' := by
      intro c d
      apply LinearMap.ext
      intro z
      exact Prod.ext (DFunLike.congr_fun (map_add a₁ c d) z.1)
        (DFunLike.congr_fun (map_add a₂ c d) z.2)
    map_smul' := by
      intro a c
      apply LinearMap.ext
      intro z
      exact Prod.ext (DFunLike.congr_fun (map_smul a₁ a c) z.1)
        (DFunLike.congr_fun (map_smul a₂ a c) z.2) }

theorem originalFirstPerturbLiteralJetRightBilinear_eval31 (M : Omission T b) (h : S ⊆ T)
    (J : ℕ) (n m p : ℤ) (e : n + m = p)
    (c : M.literalPolyJetHomTerm31 S h false false J m)
    (z : M.literalPolyJetHomTerm31 S h false false J n ×
      M.literalPolyJetHomTerm31 S h false false J (n - 1)) :
    originalFirstPerturbLiteralJetRightBilinear31 M h J n m p e c z =
      (M.literalPolyJetPMul31 S h false false false J e z.1 c,
        M.literalPolyJetPMul31 S h false false false J
          (show (n - 1) + m = p - 1 by omega) z.2 c) := rfl

#print axioms originalFirstPerturbLiteralJetRightBilinear31
#print axioms originalFirstPerturbLiteralJetRightBilinear_eval31
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
