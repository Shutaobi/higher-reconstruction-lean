import HigherReconstruction.HRMarkedCFRealActualFactorCoordinates31
import HigherReconstruction.HRMarkedCFOriginalNoPole31

/-! Both denominators of the same original real-face factor graph are
nonzero. The factor with two real vertices has no angular edges at
all; an independent model is not introduced for it. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace
open Motion.Stokes.Configuration
open scoped Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {a m : ℕ}
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 140000

theorem cfRealActualFactorNoPole31 (B : Factor a m) (x : B.X (K:=K)) (e : B.Axis) :
    let p := cfRealFactorPoint31 B x (.inl (B.edge e).1)
    let q := cfRealFactorPoint31 B x (B.edge e).2
    radius (q-p) ≠ 0 ∧ radius (q-bar p) ≠ 0 := by
  cases B with
  | ground => exact Fin.elim0 e
  | graph G => exact cfOriginalGraph_noPole31 G x e

#print axioms cfRealActualFactorNoPole31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace
