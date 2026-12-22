import HigherReconstruction.HRMarkedCFRealFaceArcSplit31
import HigherReconstruction.HRMarkedCFRealFaceFactorGraphs31

/-! Canonical real Type-(a) row axes fix the original inside/outside arc
of each selected edge. The angular chart may have another column
ordering. These are not conflated, even when some dimensions vanish. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (L : F.Labels) (h : F.Clean)
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 140000

abbrev CFRealActualAxes31 :=
  (cfActualInnerFactor31 F L h).factor.Axis ⊕ (cfActualOutsideFactor31 F L h).factor.Axis

def cfRealActualAxes31 : CFRealActualAxes31 F L h ≃ ↥G.arcs :=
  (Equiv.sumCongr (cfActualInnerFactor31 F L h).axes
    (cfActualOutsideFactor31 F L h).axes).trans (cfRealFaceArcSplit31 F h)

theorem cfRealFactorAxis_inner31 (e : (cfActualInnerFactor31 F L h).factor.Axis) :
    ((cfRealActualAxes31 F L h) (.inl e)).val =
      L.innerArc ((cfActualInnerFactor31 F L h).factor.edge e) :=
  (cfActualInnerFactor_edges31 F L h e).symm

theorem cfRealFactorAxis_outer31 (e : (cfActualOutsideFactor31 F L h).factor.Axis) :
    F.contracted ((cfRealActualAxes31 F L h) (.inr e)) =
      L.outerArc ((cfActualOutsideFactor31 F L h).factor.edge e) :=
  (cfActualOutsideFactor_edges31 F L h e).symm

theorem cfRealActualAxis_inside31 (e : (cfActualInnerFactor31 F L h).factor.Axis) :
    let a := ((cfRealActualAxes31 F L h) (.inl e)).val
    a.1 ∈ F.aerials ∧ inside F.aerials F.grounds a.2 :=
  (Finset.mem_filter.mp ((cfActualInnerFactor31 F L h).axes e).property).2

theorem cfRealActualAxis_outside31 (e : (cfActualOutsideFactor31 F L h).factor.Axis) :
    ((cfRealActualAxes31 F L h) (.inr e)).val.1 ∉ F.aerials :=
  (Finset.mem_filter.mp ((cfActualOutsideFactor31 F L h).axes e).property).2

#print axioms cfRealFactorAxis_inner31
#print axioms cfRealFactorAxis_outer31
#print axioms cfRealActualAxis_inside31
#print axioms cfRealActualAxis_outside31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
