import HigherReconstruction.HRMarkedCFRealFactorChartLinearity31

/-! Actual iterated factor integrals for the original factor types.
This proves separation of scalar-factor densities and independence
of order for those separable functions. No interchange is asserted
for arbitrary functions. Identifying the original oriented face
integral with the iterated integral is a distinct analytical input. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace
open scoped Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K] {k : Type} [Field k]
variable (A : Analytic K k) {a m c n : ℕ} (S : Factor a m) (T : Factor c n)
set_option maxHeartbeats 600000

def cfFactorIteratedIntegral31 (f : S.X (K:=K) × T.X (K:=K) → K) : K :=
  S.integral A (fun x => T.integral A (fun y => f (x,y)))

theorem cfFactorIteratedIntegral_neg31 (f : S.X (K:=K) × T.X (K:=K) → K) :
    cfFactorIteratedIntegral31 A S T (-f) = -cfFactorIteratedIntegral31 A S T f := by
  unfold cfFactorIteratedIntegral31
  have e : (fun x : S.X (K:=K) => T.integral A (fun y => (-f) (x,y))) =
      -(fun x : S.X (K:=K) => T.integral A (fun y => f (x,y))) :=
    funext (fun x => cfFactorIntegral_neg31 A T (fun y => f (x,y)))
  rw [e,cfFactorIntegral_neg31]

theorem cfFactorIteratedIntegral_product31 (law : CFChartConstMul31 A)
    (f : S.X (K:=K) → K) (g : T.X (K:=K) → K) :
    cfFactorIteratedIntegral31 A S T (fun p => f p.1 * g p.2) =
      S.integral A f * T.integral A g := by
  unfold cfFactorIteratedIntegral31
  have e : (fun x : S.X (K:=K) => T.integral A (fun y => f x * g y)) =
      (fun x : S.X (K:=K) => f x * T.integral A g) :=
    funext (fun x => cfFactorIntegral_constMul31 A law T (f x) g)
  rw [e,cfFactorIntegral_rightMul31 A law]

theorem cfFactorIteratedIntegral_reverse_product31 (law : CFChartConstMul31 A)
    (f : S.X (K:=K) → K) (g : T.X (K:=K) → K) :
    cfFactorIteratedIntegral31 A T S (fun p => f p.2 * g p.1) =
      S.integral A f * T.integral A g := by
  have e : (fun p : T.X (K:=K) × S.X (K:=K) => f p.2 * g p.1) =
      (fun p : T.X (K:=K) × S.X (K:=K) => g p.1 * f p.2) := funext (fun p => mul_comm _ _)
  rw [e]
  exact (cfFactorIteratedIntegral_product31 A T S law g f).trans (mul_comm _ _)

#print axioms cfFactorIteratedIntegral_neg31
#print axioms cfFactorIteratedIntegral_product31
#print axioms cfFactorIteratedIntegral_reverse_product31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace
