import HigherReconstruction.HRMarkedCFRealActualNearPairContinuity31
import HigherReconstruction.HRMarkedCFRealActualExternalFaceNoPole31

/-! Continuous extension of the exact original real boundary exterior
angle form, using two genuine nonzero denominators at the marked
contracted edge, not an assertion about integral or corners. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Topology Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [TopologicalSpace K] [IsTopologicalRing K] [ContinuousInv₀ K]
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (h : F.Clean)
  (x : (cfRealNearInner31 F h).X (K:=K)) (y : (cfRealNearOuter31 F h).X (K:=K))
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 155000

omit [IsStrictOrderedRing K] in
def cfRealActualNearRawRow31 (j : Option (cfRealNearInner31 F h).Axis)
    (l : Option (cfRealNearOuter31 F h).Axis) (e : Arc b m) (t : K × K) : K :=
  let p := cfRealNearDirectionPair31 F h x y t.1 t.2 j l (.inl e.1)
  let q := cfRealNearDirectionPair31 F h x y t.1 t.2 j l e.2
  cfRealAmbientProp31 p.1 q.1 p.2 q.2

theorem cfRealActualExternalFace_continuous31 (j : Option (cfRealNearInner31 F h).Axis)
    (l : Option (cfRealNearOuter31 F h).Axis) (e : (cfRealNearOuter31 F h).Axis) :
    ContinuousAt (cfRealActualNearRawRow31 F h x y j l
      ((cfRealActualAxes31 F (cfActualRealFaceLabels31 F) h) (.inr e)).val) ((0,0) : K × K) := by
  let a := ((cfRealActualAxes31 F (cfActualRealFaceLabels31 F) h) (.inr e)).val
  let P (t : K × K) := cfRealNearDirectionPair31 F h x y t.1 t.2 j l (.inl a.1)
  let Q (t : K × K) := cfRealNearDirectionPair31 F h x y t.1 t.2 j l a.2
  have hp : Continuous P := cfRealActualNearPair_continuous31 F h x y j l (.inl a.1)
  have hq : Continuous Q := cfRealActualNearPair_continuous31 F h x y j l a.2
  have hb : Continuous (bar : K × K → K × K) := continuous_fst.prodMk continuous_snd.neg
  have hp1 : Continuous (fun t => (P t).1) := continuous_fst.comp hp
  have hp2 : Continuous (fun t => (P t).2) := continuous_snd.comp hp
  have hq1 : Continuous (fun t => (Q t).1) := continuous_fst.comp hq
  have hq2 : Continuous (fun t => (Q t).2) := continuous_snd.comp hq
  have hd := (hq1.sub hp1).prodMk (hq2.sub hp2)
  have hr := (hq1.sub (hb.comp hp1)).prodMk (hq2.sub (hb.comp hp2))
  have hn := cfRealActualExternalFaceNoPole31 F h x y j l e
  have hd0 : ContinuousAt (fun t : K × K => dArg ((Q t).1-(P t).1) ((Q t).2-(P t).2)) (0,0) :=
    ContinuousAt.comp (f := fun t : K × K => ((Q t).1-(P t).1,(Q t).2-(P t).2))
      (x := ((0,0):K × K))
      (cfActualDArg_continuousAt31 ((Q (0,0)).1-(P (0,0)).1) ((Q (0,0)).2-(P (0,0)).2) hn.1) hd.continuousAt
  have hr0 : ContinuousAt (fun t : K × K => dArg ((Q t).1-bar (P t).1) ((Q t).2-bar (P t).2)) (0,0) :=
    ContinuousAt.comp (f := fun t : K × K => ((Q t).1-bar (P t).1,(Q t).2-bar (P t).2))
      (x := ((0,0):K × K))
      (cfActualDArg_continuousAt31 ((Q (0,0)).1-bar (P (0,0)).1) ((Q (0,0)).2-bar (P (0,0)).2) hn.2) hr.continuousAt
  exact hd0.sub hr0

#print axioms cfRealActualExternalFace_continuous31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
