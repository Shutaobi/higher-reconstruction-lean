import HigherReconstruction.HRMarkedCFRealDirectionalColumns31
import HigherReconstruction.HRMarkedCFActualArgContinuous31

/-! Give each actual factor the subspace topology of its original
fixed-i chart. The exceptional two-ground factor has the one-point
topology. No surrogate coordinate space is introduced. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace
open Motion.Stokes.Configuration
open scoped Topology Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K] [TopologicalSpace K] {a m : ℕ}
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000

def cfRealActualFactorTopology31 (B : Factor a m) : TopologicalSpace (B.X (K:=K)) :=
  match B with
  | .ground => ⊥
  | .graph (b:=b) _ => inferInstanceAs (TopologicalSpace (OpenChart K b m))

theorem cfRealActualFactorPoint_continuous31 (B : Factor a m) (v : Fin a ⊕ Fin m) :
    letI : TopologicalSpace (B.X (K:=K)) := cfRealActualFactorTopology31 (K:=K) B
    Continuous (fun x : B.X (K:=K) => cfRealFactorPoint31 (K:=K) B x v) := by
  cases B with
  | ground => exact continuous_const
  | graph G =>
    change Continuous (fun x : OpenChart K _ _ => point x.val v)
    cases v with
    | inl i =>
      cases i using Fin.cases with
      | zero => exact continuous_const
      | succ i =>
        exact ((continuous_apply (.inl (i,false))).comp continuous_subtype_val).prodMk
          ((continuous_apply (.inl (i,true))).comp continuous_subtype_val)
    | inr j =>
      exact ((continuous_apply (.inr j)).comp continuous_subtype_val).prodMk continuous_const

theorem cfRealActualFactorDirectionPair_continuous31 (B : Factor a m) (j : Option B.Axis)
    (v : Fin a ⊕ Fin m) :
    letI : TopologicalSpace (B.X (K:=K)) := cfRealActualFactorTopology31 (K:=K) B
    Continuous (fun x : B.X (K:=K) => RealFace.cfRealFactorDirectionalPair31 B x j v) := by
  letI : TopologicalSpace (B.X (K:=K)) := cfRealActualFactorTopology31 (K:=K) B
  exact (cfRealActualFactorPoint_continuous31 (K:=K) B v).prodMk continuous_const

#print axioms cfRealActualFactorPoint_continuous31
#print axioms cfRealActualFactorDirectionPair_continuous31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace
