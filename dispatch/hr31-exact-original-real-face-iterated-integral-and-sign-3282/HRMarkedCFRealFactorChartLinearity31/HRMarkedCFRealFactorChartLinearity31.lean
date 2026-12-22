import HigherReconstruction.DiagonalAngularFaceParametricProduct

/-! Scalar multiplication and negation for the actual original
factor integrals. The ground-only branch is the original point
evaluation; the graph branch reads the same analytic chart. For
Lebesgue integration, constant multiplication is the usual
scalar-linearity law, not a product-face assumption. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace
open scoped Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K] {k : Type} [Field k]
variable (A : Analytic K k)
set_option maxHeartbeats 500000

def CFChartConstMul31 : Prop :=
  ∀ b m (c : K) (f : OpenChart K b m → K),
    A.chart b m (fun p => c * f p) = c * A.chart b m f

theorem cfFactorIntegral_constMul31 (law : CFChartConstMul31 A)
    {a m : ℕ} (B : Factor a m) (c : K) (f : B.X (K:=K) → K) :
    B.integral A (fun p => c * f p) = c * B.integral A f := by
  cases B with
  | ground => rfl
  | graph G => exact law _ _ c f

theorem cfFactorIntegral_rightMul31 (law : CFChartConstMul31 A)
    {a m : ℕ} (B : Factor a m) (c : K) (f : B.X (K:=K) → K) :
    B.integral A (fun p => f p * c) = B.integral A f * c := by
  simpa only [mul_comm c] using cfFactorIntegral_constMul31 A law B c f

theorem cfFactorIntegral_neg31 {a m : ℕ} (B : Factor a m) (f : B.X (K:=K) → K) :
    B.integral A (-f) = -B.integral A f := by
  cases B with
  | ground => rfl
  | graph G => exact A.negative _ _ f

#print axioms cfFactorIntegral_constMul31
#print axioms cfFactorIntegral_rightMul31
#print axioms cfFactorIntegral_neg31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace
