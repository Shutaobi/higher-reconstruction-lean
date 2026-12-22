import HigherReconstruction.HRMarkedCFActualFactorChartTopology31

/-! Continuity into the very same actual factor topology from its
full original point read. Each slot really is the corresponding
aerial or ground coordinate, not a detached Euclidean replacement. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace
open Motion.Stokes.Configuration
open scoped Topology Classical
universe z w
variable {K : Type z} [Field K] [LinearOrder K] [TopologicalSpace K]
variable {X : Type w} [TopologicalSpace X] {a m : ℕ}
set_option maxHeartbeats 1100000

theorem cfRealActualFactor_continuousFromPoints31 (B : Factor a m) (f : X → B.X (K:=K))
    (hf : ∀ v : Fin a ⊕ Fin m,
      Continuous (fun x => cfRealFactorPoint31 (K:=K) B (f x) v)) :
    letI : TopologicalSpace (B.X (K:=K)) := cfRealActualFactorTopology31 (K:=K) B
    Continuous f := by
  cases B with
  | ground =>
    letI : TopologicalSpace (Factor.ground.X (K:=K)) :=
      cfRealActualFactorTopology31 (K:=K) Factor.ground
    have he : f = (fun _ => (PUnit.unit : Factor.ground.X (K:=K))) :=
      by
        funext x
        have hu (u : PUnit.{z+1}) : u = PUnit.unit := by cases u; rfl
        exact hu (f x)
    rw [he]
    exact continuous_const
  | graph G =>
    let U : X → OpenChart K _ _ := f
    change Continuous U
    have hc : Continuous (fun x : X => (U x).val) := by
      apply continuous_pi
      intro v
      rcases v with ⟨i,b⟩ | j
      · cases b
        · exact (hf (.inl i.succ)).fst
        · exact (hf (.inl i.succ)).snd
      · exact (hf (.inr j)).fst
    exact hc.subtype_mk _

#print axioms cfRealActualFactor_continuousFromPoints31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace
