import HigherReconstruction.HRMarkedCFRealActualFactorCoordinates31

/-! Positivity, distinctness and order are properties of each genuinely
selected factor chart, not new hypotheses on arbitrary coordinates. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace
open Motion.Stokes.Configuration
open scoped Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {a m : ℕ}
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 145000

omit [IsStrictOrderedRing K] in
theorem cfRealActualFactorAirPositive31 (B : Factor a m) (x : B.X (K:=K)) (i : Fin a) :
    0 < (cfRealFactorPoint31 B x (.inl i)).2 := by
  cases B with
  | ground => exact Fin.elim0 i
  | graph => exact x.property.1 i

omit [IsStrictOrderedRing K] in
theorem cfRealActualFactorAirInjective31 (B : Factor a m) (x : B.X (K:=K)) :
    Function.Injective (fun i : Fin a => cfRealFactorPoint31 B x (.inl i)) := by
  cases B with
  | ground => intro i; exact Fin.elim0 i
  | graph => exact x.property.2.1

theorem cfRealActualFactorGroundIncreasing31 (B : Factor a m) (x : B.X (K:=K)) :
    StrictMono (fun i : Fin m => (cfRealFactorPoint31 B x (.inr i)).1) := by
  cases B with
  | ground =>
    intro i j h
    change (i.val : K) < (j.val : K)
    exact_mod_cast (show i.val < j.val from h)
  | graph => exact x.property.2.2

#print axioms cfRealActualFactorAirPositive31
#print axioms cfRealActualFactorAirInjective31
#print axioms cfRealActualFactorGroundIncreasing31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace
