import HigherReconstruction.HRMarkedCFRealActualBoundaryMatrixLimit31
import HigherReconstruction.HRMarkedCFRealActualParentPrintedProp31

/-! The whole original ordered near matrix at a genuine admissible
positive scale is literally the original CF printed gauge's matrix.
Both sides use the same original parent edge and the same factor
column, including directions from the other factor. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Topology Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (h : F.Clean)
  (x : (cfRealNearInner31 F h).X (K:=K)) (y : (cfRealNearOuter31 F h).X (K:=K))
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 155000

def cfRealActualPositivePrintedMatrix31 (t : K × K) (ht : 0<t.1)
    (gaps : cfRealActualRawGaps31 (cfRealNearInner31 F h) (cfRealNearOuter31 F h)
      x y (cfRealExactGroundMark31 F) t.1) :
    Matrix (CFRealActualNearAxis31 F h) (CFRealActualNearAxis31 F h) K :=
  Matrix.of fun i c =>
    let j := Sum.elim some (fun _ => none) c
    let l := Sum.elim (fun _ => none) some c
    let a := ((cfRealActualAxes31 F (cfActualRealFaceLabels31 F) h) i).val
    let U := cfRealActualNearConfig31 F h x y t.1 ht gaps
    let v := cfRealNearParentRawTangent31 F h x y t.1 t.2 j l
    form (cfNormalizeAffineRaw31 U) (cfNormalizeRawVelocity31 U v) a.1 a.2

theorem cfRealActualPositivePrintedMatrix_raw31 (t : K × K) (ht : 0<t.1)
    (gaps : cfRealActualRawGaps31 (cfRealNearInner31 F h) (cfRealNearOuter31 F h)
      x y (cfRealExactGroundMark31 F) t.1) :
    cfRealActualPositivePrintedMatrix31 F h x y t ht gaps = cfRealActualNearRawMatrix31 F h x y t := by
  apply Matrix.ext
  intro i c
  exact cfRealActualNearParentPrintedProp31 F h x y t.1 t.2
    (Sum.elim some (fun _ => none) c) (Sum.elim (fun _ => none) some c) ht gaps
    ((cfRealActualAxes31 F (cfActualRealFaceLabels31 F) h) i).val

#print axioms cfRealActualPositivePrintedMatrix_raw31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
