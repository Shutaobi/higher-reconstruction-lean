import HigherReconstruction.HRMarkedCFRealDirectionalColumns31
import HigherReconstruction.HRMarkedCFRealFaceFactorAxes31

/-! Original real collision graph's actual normalized rows. An inside
row is the literal unchanged affine-invariant row after cancellation
at nonzero normal scale. An outside row is evaluated at zero normal
scale and velocity. The original parent-arc identification is retained. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K]
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (L : F.Labels) (h : F.Clean)
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 150000

abbrev cfRealInnerActualGraph31 := (cfActualInnerFactor31 F L h).factor
abbrev cfRealOuterActualGraph31 := (cfActualOutsideFactor31 F L h).factor

def cfRealActualInnerRegularized31 (x : (cfRealInnerActualGraph31 F L h).X (K:=K))
    (e : (cfRealInnerActualGraph31 F L h).Axis)
    (j : Option (cfRealInnerActualGraph31 F L h).Axis) : K :=
  cfRealFactorSourceForm31 (cfDecodeInnerArc31 F L ((cfActualInnerFactor31 F L h).axes e))
    (cfRealFactorDirectionalPair31 (cfRealInnerActualGraph31 F L h) x j)

theorem cfRealActualInner_isFactor31 (x : (cfRealInnerActualGraph31 F L h).X (K:=K))
    (e : (cfRealInnerActualGraph31 F L h).Axis)
    (j : Option (cfRealInnerActualGraph31 F L h).Axis) :
    cfRealActualInnerRegularized31 F L h x e j =
      cfRealFactorSourceForm31 ((cfRealInnerActualGraph31 F L h).edge e)
        (cfRealFactorDirectionalPair31 (cfRealInnerActualGraph31 F L h) x j) := by
  rw [cfRealActualInnerRegularized31,(cfActualInnerFactor31 F L h).edge e]

theorem cfRealActualInner_fromParent31 (x : (cfRealInnerActualGraph31 F L h).X (K:=K))
    (y : (cfRealOuterActualGraph31 F L h).X (K:=K))
    (e : (cfRealInnerActualGraph31 F L h).Axis)
    (j : Option (cfRealInnerActualGraph31 F L h).Axis)
    (l : Option (cfRealOuterActualGraph31 F L h).Axis)
    (a s da ds : K) (hs : s ≠ 0) :
    cfRealInsertedParentForm31 F L a s da ds
        (cfRealFactorDirectionalPair31 (cfRealInnerActualGraph31 F L h) x j)
        (cfRealFactorDirectionalPair31 (cfRealOuterActualGraph31 F L h) y l)
        ((cfRealActualAxes31 F L h) (.inl e)).val =
      cfRealActualInnerRegularized31 F L h x e j :=
  cfRealInsertedInner31 F L a s da ds _ _ ((cfActualInnerFactor31 F L h).axes e) hs

def cfRealActualOuterBoundary31 (x : (cfRealInnerActualGraph31 F L h).X (K:=K))
    (y : (cfRealOuterActualGraph31 F L h).X (K:=K))
    (e : (cfRealOuterActualGraph31 F L h).Axis)
    (j : Option (cfRealInnerActualGraph31 F L h).Axis) (l : Option (cfRealOuterActualGraph31 F L h).Axis) : K :=
  let P := cfRealFactorDirectionalPair31 (cfRealInnerActualGraph31 F L h) x j
  let Q := cfRealFactorDirectionalPair31 (cfRealOuterActualGraph31 F L h) y l
  let z := Q (cfRealOuterMark31 F L)
  cfRealInsertedParentForm31 F L z.1.1 0 z.2.1 0 P Q ((cfRealActualAxes31 F L h) (.inr e)).val

theorem cfRealActualOuter_isFactor31 (x : (cfRealInnerActualGraph31 F L h).X (K:=K))
    (y : (cfRealOuterActualGraph31 F L h).X (K:=K))
    (e : (cfRealOuterActualGraph31 F L h).Axis)
    (j : Option (cfRealInnerActualGraph31 F L h).Axis) (l : Option (cfRealOuterActualGraph31 F L h).Axis) :
    cfRealActualOuterBoundary31 F L h x y e j l =
      cfRealFactorSourceForm31 ((cfRealOuterActualGraph31 F L h).edge e)
        (cfRealFactorDirectionalPair31 (cfRealOuterActualGraph31 F L h) y l) := by
  rw [(cfActualOutsideFactor31 F L h).edge e]
  apply cfRealInsertedOuter31 F L _ _ _ _ ((cfActualOutsideFactor31 F L h).axes e)
  exact cfRealFactorDirectionalGround31 (cfRealOuterActualGraph31 F L h) y l (L.og.symm none)

#print axioms cfRealActualInner_isFactor31
#print axioms cfRealActualInner_fromParent31
#print axioms cfRealActualOuter_isFactor31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
