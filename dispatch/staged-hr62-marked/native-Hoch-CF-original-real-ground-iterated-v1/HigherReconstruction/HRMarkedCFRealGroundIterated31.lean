import HigherReconstruction.HRMarkedCFRealActualIteratedFace31

/-! The actual zero-dimensional factor is the two-ground chart,
with determinant 1 and integration by the original point evaluation.
With such a factor, separation of the actual density needs no extra
linearity or Fubini assumption on either chart. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace
open scoped Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K] {k : Type} [Field k]
set_option maxHeartbeats 650000

omit [LinearOrder K] in
theorem cfFactorGroundDensity31 (x : PUnit.{z+1}) :
    Factor.ground.density (K:=K) x = 1 := by
  letI : IsEmpty Factor.ground.Axis := ⟨fun i => Fin.elim0 i⟩
  exact Matrix.det_isEmpty

variable (A : Analytic K k) {a m c n : ℕ} (S : Factor a m) (T : Factor c n)

theorem cfFactorGroundLeft_product31 (g : T.X (K:=K) → K) :
    cfFactorIteratedIntegral31 A .ground T (fun p => Factor.ground.density p.1 * g p.2) =
      Factor.ground.integral A Factor.ground.density * T.integral A g := by
  change T.integral A (fun y => Factor.ground.density (K:=K) PUnit.unit * g y) =
    Factor.ground.density (K:=K) PUnit.unit * T.integral A g
  simp only [cfFactorGroundDensity31,one_mul]

theorem cfFactorGroundRight_product31 (f : S.X (K:=K) → K) :
    cfFactorIteratedIntegral31 A S .ground (fun p => f p.1 * Factor.ground.density p.2) =
      S.integral A f * Factor.ground.integral A Factor.ground.density := by
  change S.integral A (fun x => f x * Factor.ground.density (K:=K) PUnit.unit) =
    S.integral A f * Factor.ground.density (K:=K) PUnit.unit
  simp only [cfFactorGroundDensity31,mul_one]

theorem cfFactorNoAerial_product31 (h : a = 0 ∨ c = 0) :
    cfFactorIteratedIntegral31 A S T (fun p => S.density p.1 * T.density p.2) =
      S.integral A S.density * T.integral A T.density := by
  rcases h with h|h
  · cases S with
    | ground => exact cfFactorGroundLeft_product31 A T T.density
    | graph G => omega
  · cases T with
    | ground => exact cfFactorGroundRight_product31 A S S.density
    | graph G => omega

#print axioms cfFactorGroundDensity31
#print axioms cfFactorGroundLeft_product31
#print axioms cfFactorGroundRight_product31
#print axioms cfFactorNoAerial_product31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace
