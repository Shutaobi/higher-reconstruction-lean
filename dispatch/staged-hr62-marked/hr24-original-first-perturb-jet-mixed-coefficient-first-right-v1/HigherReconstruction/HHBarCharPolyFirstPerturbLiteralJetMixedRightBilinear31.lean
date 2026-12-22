import HigherReconstruction.HHBarCharPolyFirstPerturbLiteralJetRightBilinear31

/-! The actual two-coordinate graded right action on mixed incoming colors.
Only the coefficient-first action map and its readback are given; no
differential, right dg module, or reconstruction is inferred. -/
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

/-- An incoming arrow i to j acts on both terms of the genuine j-to-false
pair and produces the i-to-false pair, with the same right coefficient. -/
def originalFirstPerturbLiteralJetMixedRightBilinear31 (M : Omission T b) (h : S ⊆ T)
    (i j : Bool) (J : ℕ) (n m p : ℤ) (e : n + m = p) :
    M.literalPolyJetHomTerm31 S h i j J m →ₗ[RelativeJetRing k J]
      ((M.literalPolyJetHomTerm31 S h j false J n ×
        M.literalPolyJetHomTerm31 S h j false J (n - 1)) →ₗ[RelativeJetRing k J]
      (M.literalPolyJetHomTerm31 S h i false J p ×
        M.literalPolyJetHomTerm31 S h i false J (p - 1))) :=
  let a₁ : M.literalPolyJetHomTerm31 S h i j J m →ₗ[RelativeJetRing k J]
      M.literalPolyJetHomTerm31 S h j false J n →ₗ[RelativeJetRing k J]
        M.literalPolyJetHomTerm31 S h i false J p :=
    (M.literalPolyJetPMul31 S h i j false J e).flip
  let a₂ : M.literalPolyJetHomTerm31 S h i j J m →ₗ[RelativeJetRing k J]
      M.literalPolyJetHomTerm31 S h j false J (n - 1) →ₗ[RelativeJetRing k J]
        M.literalPolyJetHomTerm31 S h i false J (p - 1) :=
    (M.literalPolyJetPMul31 S h i j false J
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

theorem originalFirstPerturbLiteralJetMixedRightBilinear_eval31
    (M : Omission T b) (h : S ⊆ T) (i j : Bool) (J : ℕ) (n m p : ℤ) (e : n + m = p)
    (c : M.literalPolyJetHomTerm31 S h i j J m)
    (z : M.literalPolyJetHomTerm31 S h j false J n ×
      M.literalPolyJetHomTerm31 S h j false J (n - 1)) :
    originalFirstPerturbLiteralJetMixedRightBilinear31 M h i j J n m p e c z =
      (M.literalPolyJetPMul31 S h i j false J e z.1 c,
        M.literalPolyJetPMul31 S h i j false J
          (show (n - 1) + m = p - 1 by omega) z.2 c) := rfl

theorem originalFirstPerturbLiteralJetMixedRightBilinear_false31
    (M : Omission T b) (h : S ⊆ T) (J : ℕ) (n m p : ℤ) (e : n + m = p) :
    originalFirstPerturbLiteralJetMixedRightBilinear31 M h false false J n m p e =
      originalFirstPerturbLiteralJetRightBilinear31 M h J n m p e := by
  apply LinearMap.ext
  intro c
  apply LinearMap.ext
  intro z
  exact (originalFirstPerturbLiteralJetMixedRightBilinear_eval31 M h false false J n m p e c z).trans
    (originalFirstPerturbLiteralJetRightBilinear_eval31 M h J n m p e c z).symm

#print axioms originalFirstPerturbLiteralJetMixedRightBilinear31
#print axioms originalFirstPerturbLiteralJetMixedRightBilinear_eval31
#print axioms originalFirstPerturbLiteralJetMixedRightBilinear_false31
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
