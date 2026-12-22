import HigherReconstruction.HRMarkedCFRealFaceFactorGraphs31
import HigherReconstruction.HRMarkedCFAffinePropagator31

/-! Point and tangent readback for the actual ordered CF factors,
including the case of a pair of real points and no aerial vertex.
This is the same graph coupling as `Factor.rows`, not a new density. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace
open Motion.Stokes.Configuration
open scoped Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K] {a m : ℕ}
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 145000

def cfRealAmbientProp31 (p q dp dq : K × K) : K :=
  dArg (q-p) (dq-dp) - dArg (q-bar p) (dq-bar dp)

omit [LinearOrder K] in
theorem cfRealAmbientProp_zero31 (p q : K × K) :
    cfRealAmbientProp31 p q 0 0 = 0 := by
  simp [cfRealAmbientProp31,dArg,bar]

def cfRealFactorPoint31 (B : Factor a m) (x : B.X (K:=K)) (v : Fin a ⊕ Fin m) : K × K :=
  match B with
  | .ground => Sum.elim Fin.elim0 (fun (j : Fin 2) => ((j.val : K),0)) v
  | .graph _ => point x.val v

def cfRealFactorVelocity31 (B : Factor a m) (j : B.Axis) (v : Fin a ⊕ Fin m) : K × K :=
  match B with
  | .ground => Fin.elim0 j
  | .graph _ => tangent (Pi.single j (1 : K)) v

theorem cfRealFactorPoint_ground31 (B : Factor a m) (x : B.X (K:=K)) (j : Fin m) :
    (cfRealFactorPoint31 B x (.inr j)).2 = 0 := by
  cases B <;> rfl

omit [LinearOrder K] in
theorem cfRealFactorVelocity_ground31 (B : Factor a m) (j : B.Axis) (i : Fin m) :
    (cfRealFactorVelocity31 (K:=K) B j (.inr i)).2 = 0 := by
  cases B with
  | ground => exact Fin.elim0 j
  | graph => rfl

theorem cfRealFactorCoordinateRow31 (B : Factor a m) (x : B.X (K:=K)) (i j : B.Axis) :
    cfRealAmbientProp31 (cfRealFactorPoint31 B x (.inl (B.edge i).1))
      (cfRealFactorPoint31 B x (B.edge i).2)
      (cfRealFactorVelocity31 B j (.inl (B.edge i).1))
      (cfRealFactorVelocity31 B j (B.edge i).2) = (B.rows x) i j := by
  cases B with
  | ground => exact Fin.elim0 i
  | graph => rfl

#print axioms cfRealAmbientProp_zero31
#print axioms cfRealFactorPoint_ground31
#print axioms cfRealFactorVelocity_ground31
#print axioms cfRealFactorCoordinateRow31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace
