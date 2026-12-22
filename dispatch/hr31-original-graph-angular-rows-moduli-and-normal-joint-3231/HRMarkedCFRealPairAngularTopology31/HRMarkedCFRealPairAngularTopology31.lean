import HigherReconstruction.HRMarkedCFRealActualNearChartJointTopology31
import HigherReconstruction.HRMarkedCFRealActualFactorNoPole31

/-! A topology lemma for the same original pair propagator, evaluated
at two continuously varying point-direction pairs. Both denominators
must be genuinely nonzero at the point of evaluation. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Topology
universe z u
variable {K : Type z} [Field K] [TopologicalSpace K] [IsTopologicalRing K] [ContinuousInv₀ K]
variable {J : Type u} [TopologicalSpace J]
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 150000

theorem cfRealPairAngular_continuousAt31 (P Q : J → CFRealPointDirection31 K)
    (hp : Continuous P) (hq : Continuous Q) (w : J)
    (hn : radius ((Q w).1-(P w).1) ≠ 0 ∧ radius ((Q w).1-bar (P w).1) ≠ 0) :
    ContinuousAt (fun t => cfRealAmbientProp31 (P t).1 (Q t).1 (P t).2 (Q t).2) w := by
  have hb : Continuous (bar : K × K → K × K) := continuous_fst.prodMk continuous_snd.neg
  have hp1 : Continuous (fun t => (P t).1) := continuous_fst.comp hp
  have hp2 : Continuous (fun t => (P t).2) := continuous_snd.comp hp
  have hq1 : Continuous (fun t => (Q t).1) := continuous_fst.comp hq
  have hq2 : Continuous (fun t => (Q t).2) := continuous_snd.comp hq
  have hd := (hq1.sub hp1).prodMk (hq2.sub hp2)
  have hr := (hq1.sub (hb.comp hp1)).prodMk (hq2.sub (hb.comp hp2))
  have hd0 : ContinuousAt (fun t : J => dArg ((Q t).1-(P t).1) ((Q t).2-(P t).2)) w :=
    ContinuousAt.comp (f := fun t : J => ((Q t).1-(P t).1,(Q t).2-(P t).2)) (x:=w)
      (cfActualDArg_continuousAt31 ((Q w).1-(P w).1) ((Q w).2-(P w).2) hn.1) hd.continuousAt
  have hr0 : ContinuousAt (fun t : J => dArg ((Q t).1-bar (P t).1) ((Q t).2-bar (P t).2)) w :=
    ContinuousAt.comp (f := fun t : J => ((Q t).1-bar (P t).1,(Q t).2-bar (P t).2)) (x:=w)
      (cfActualDArg_continuousAt31 ((Q w).1-bar (P w).1) ((Q w).2-bar (P w).2) hn.2) hr.continuousAt
  exact hd0.sub hr0

variable [LinearOrder K] [IsStrictOrderedRing K] {a m : ℕ}

theorem cfRealActualFactorSourceForm_continuous31 (B : Factor a m) (e : B.Axis) (j : Option B.Axis) :
    letI : TopologicalSpace (B.X (K:=K)) := cfRealActualFactorTopology31 (K:=K) B
    Continuous (fun x : B.X (K:=K) => cfRealFactorSourceForm31 (B.edge e) (cfRealFactorDirectionalPair31 B x j)) := by
  letI : TopologicalSpace (B.X (K:=K)) := cfRealActualFactorTopology31 (K:=K) B
  apply continuous_iff_continuousAt.mpr
  intro x
  exact cfRealPairAngular_continuousAt31
    (fun u : B.X (K:=K) => cfRealFactorDirectionalPair31 B u j (.inl (B.edge e).1))
    (fun u : B.X (K:=K) => cfRealFactorDirectionalPair31 B u j (B.edge e).2)
    (cfRealActualFactorDirectionPair_continuous31 (K:=K) B j (.inl (B.edge e).1))
    (cfRealActualFactorDirectionPair_continuous31 (K:=K) B j (B.edge e).2) x
    (cfRealActualFactorNoPole31 B x e)

#print axioms cfRealPairAngular_continuousAt31
#print axioms cfRealActualFactorSourceForm_continuous31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
