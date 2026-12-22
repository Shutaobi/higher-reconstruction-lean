import HROriginalKMNativeBaseChangeAtlasCartesian
import HROriginalKMNativeFreePolynomialBaseChange

/-! Genuine base change of the same native relative projective line.
The two participating local charts are the two specified polynomial
charts over the new base, and the global universal property comes from
the actual scheme gluing of their ordinary affine pullbacks. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
open HROriginalKMMarkedAffineProduct HROriginalKMPrincipalRingScheme HROriginalKMNativeBaseChangeAtlas
universe u
variable (R : Type u) [CommRing R]

def markedP1StdCover : Scheme.OpenCover.{0} (markedP1 R) :=
  Scheme.Cover.mkOfCovers Bool (fun _ => lineAffine R) (lineInclude R) (lineChart_cover R) (lineInclude_isOpen R)

variable {R} {B : Type u} [CommRing B] (s : R →+* B)

def markedP1BaseChartData : ChartData (markedP1StdCover R) (lineToBase R) (exactSpecMap s) where
  chart := fun _ => lineAffine B
  old := fun _ => exactSpecMap (MvPolynomial.map s : LineAffineRing R →+* LineAffineRing B)
  scalar := fun _ => lineAffineToBase B
  localCartesian := by
    intro a
    change IsPullback (exactSpecMap (MvPolynomial.map s : LineAffineRing R →+* LineAffineRing B))
      (lineAffineToBase B) (lineInclude R a ≫ lineToBase R) (exactSpecMap s)
    rw [lineInclude_toBase]
    exact freePolynomial_baseChange_isPullback Unit s

abbrev markedP1Pulled : Scheme.{u} := nativeBaseChanged (markedP1BaseChartData s)

abbrev markedP1PulledToOld : markedP1Pulled s ⟶ markedP1 R :=
  nativeBaseChangeToOld (markedP1BaseChartData s)

abbrev markedP1PulledToBase : markedP1Pulled s ⟶ lineBase B :=
  nativeBaseChangeToBase (markedP1BaseChartData s)

theorem markedP1Pullback_isPullback :
    IsPullback (markedP1PulledToOld s) (markedP1PulledToBase s) (lineToBase R) (exactSpecMap s) :=
  nativeBaseChange_isPullback (markedP1BaseChartData s)

theorem markedP1Pulled_chart_toOld (a : Bool) :
    nativeBaseChangeChartIncl (markedP1BaseChartData s) a ≫ markedP1PulledToOld s =
      exactSpecMap (MvPolynomial.map s : LineAffineRing R →+* LineAffineRing B) ≫ lineInclude R a :=
  nativeBaseChangeToOld_reads (markedP1BaseChartData s) a

theorem markedP1Pulled_chart_toBase (a : Bool) :
    nativeBaseChangeChartIncl (markedP1BaseChartData s) a ≫ markedP1PulledToBase s = lineAffineToBase B :=
  nativeBaseChangeToBase_reads (markedP1BaseChartData s) a

#print axioms markedP1BaseChartData
#print axioms markedP1Pullback_isPullback
#print axioms markedP1Pulled_chart_toOld
#print axioms markedP1Pulled_chart_toBase
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
