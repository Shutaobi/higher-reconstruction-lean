import HigherReconstruction.HRMarkedCFOriginalPairFraction31
import HigherReconstruction.HRMarkedCFRealActualJointPrintedLimit31

/-! On the true joint collar, use the actual normalized inner edge
and actual raw exterior edge, with unchanged ordered columns.
These pairs realize the original positive printed matrix; both
denominators of every pair are nonzero on the selected face. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Topology Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K]
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (h : F.Clean)
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 155000

def cfRealActualJointRegularizedPair31 (t : CFRealJointNormalInput31 (K:=K) F h)
    (i j : CFRealActualNearAxis31 F h) : CFRealPointDirection31 K × CFRealPointDirection31 K :=
  let j₁ := Sum.elim some (fun _ => none) j
  let j₂ := Sum.elim (fun _ => none) some j
  match i with
  | .inl e =>
    let B := cfRealNearInner31 F h
    let d := cfRealFactorDirectionalPair31 B t.1.1 j₁
    (d (.inl (B.edge e).1),d (B.edge e).2)
  | .inr e =>
    let a := ((cfRealActualAxes31 F (cfActualRealFaceLabels31 F) h) (.inr e)).val
    let d := cfRealNearDirectionPair31 F h t.1.1 t.1.2 t.2.1 t.2.2 j₁ j₂
    (d (.inl a.1),d a.2)

def cfRealActualJointRegularizedMatrix31 (t : CFRealJointNormalInput31 (K:=K) F h) :
    Matrix (CFRealActualNearAxis31 F h) (CFRealActualNearAxis31 F h) K :=
  Matrix.of fun i j =>
    let p := (cfRealActualJointRegularizedPair31 F h t i j).1
    let q := (cfRealActualJointRegularizedPair31 F h t i j).2
    cfRealAmbientProp31 p.1 q.1 p.2 q.2

variable [IsStrictOrderedRing K]

theorem cfRealActualJointRegularized_printed31
    (t : CFRealJointNormalInput31 (K:=K) F h) (ht : 0<t.2.1)
    (hg : cfRealActualRawGaps31 (cfRealNearInner31 F h) (cfRealNearOuter31 F h)
      t.1.1 t.1.2 (cfRealExactGroundMark31 F) t.2.1) :
    cfRealActualJointRegularizedMatrix31 F h t =
      cfRealActualPositivePrintedMatrix31 F h t.1.1 t.1.2 t.2 ht hg := by
  rw [cfRealActualPositivePrintedMatrix_raw31 F h t.1.1 t.1.2 t.2 ht hg]
  apply Matrix.ext
  intro i c
  let j := Sum.elim some (fun _ => none) c
  let l := Sum.elim (fun _ => none) some c
  cases i with
  | inl e =>
    have a := cfRealActualInternalRawRow_eq31 F h t.1.1 t.1.2 j l e t.2 ht
    have b := cfRealActualInner_isFactor31 F (cfActualRealFaceLabels31 F) h t.1.1 e j
    exact (a.trans b).symm
  | inr e => rfl

theorem cfRealActualJointRegularized_noPole31
    (x : (cfRealNearInner31 F h).X (K:=K)) (y : (cfRealNearOuter31 F h).X (K:=K))
    (i j : CFRealActualNearAxis31 F h) :
    let p := (cfRealActualJointRegularizedPair31 F h ((x,y),(0,0)) i j).1
    let q := (cfRealActualJointRegularizedPair31 F h ((x,y),(0,0)) i j).2
    radius (q.1-p.1) ≠ 0 ∧ radius (q.1-bar p.1) ≠ 0 := by
  let j₁ := Sum.elim some (fun _ => none) j
  let j₂ := Sum.elim (fun _ => none) some j
  cases i with
  | inl e => exact cfRealActualFactorNoPole31 (cfRealNearInner31 F h) x e
  | inr e => exact cfRealActualExternalFaceNoPole31 F h x y j₁ j₂ e

#print axioms cfRealActualJointRegularized_printed31
#print axioms cfRealActualJointRegularized_noPole31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
