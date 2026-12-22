import HigherReconstruction.HRMarkedCFRealActualOutsideGaugeAnchor31
import HigherReconstruction.HRMarkedCFRealActualParentRawTangent31
import HigherReconstruction.HRMarkedCFAerialGaugeOriginalRead31

/-! In the actual collar with a surviving aerial, fixing that literal
first outside aerial to i leaves every parent point and tangent
unchanged, after the stated aerial relabel. This aligns the exact
CF form chart with the AMM Type-(a) quotient orientation gauge. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (h : F.Clean)
  (x : (cfRealNearInner31 F h).X (K:=K)) (y : (cfRealNearOuter31 F h).X (K:=K))
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 150000

def cfRealNearOutsideGaugePerm31 (ho : 0<b+1-F.aerials.card) : Equiv.Perm (Fin (b+1)) :=
  Equiv.swap 0 (cfRealNearOuterAerialAnchor31 F ho)

theorem cfRealNearOutsideGauge_read31
    (ho : 0<b+1-F.aerials.card) (s ds : K)
    (j : Option (cfRealNearInner31 F h).Axis) (l : Option (cfRealNearOuter31 F h).Axis) (hs : 0<s)
    (gaps : cfRealActualRawGaps31 (cfRealNearInner31 F h) (cfRealNearOuter31 F h)
      x y (cfRealExactGroundMark31 F) s)
    (a : Vertex b m) :
    let σ := cfRealNearOutsideGaugePerm31 F ho
    let U := cfRealActualNearConfig31 F h x y s hs gaps
    let W := cfRealNearParentRawTangent31 F h x y s ds j l
    let U' := cfCFAerialRelabel31 σ U
    let W' := cfCFAerialRelabelVelocity31 σ W
    point (cfNormalizeAffineRaw31 U') a = cfOriginalRawPoint31 U (cfCFAerialRelabelVertex31 σ a) ∧
      tangent (cfNormalizeRawVelocity31 U' W') a = cfOriginalRawTangent31 W (cfCFAerialRelabelVertex31 σ a) := by
  let σ := cfRealNearOutsideGaugePerm31 F ho
  let U := cfRealActualNearConfig31 F h x y s hs gaps
  let W := cfRealNearParentRawTangent31 F h x y s ds j l
  let U' := cfCFAerialRelabel31 σ U
  let W' := cfCFAerialRelabelVelocity31 σ W
  let g := cfRealNearOuterAerialAnchor31 F ho
  have hσ : σ 0 = g := Equiv.swap_apply_left _ _
  have E := cfRealNearOuterAerialAnchor_pair31 F h x y ho s ds j l
  have Ep : U'.air 0 = ((0,1) : K × K) := by
    change U.air (σ 0) = _
    rw [hσ]
    exact (cfRealNearParentRawPoint_reads31 F h x y s ds j l hs gaps (.inl g)).trans
      (congrArg (fun p : CFRealPointDirection31 K => p.1) E)
  have Ev : W'.air 0 = 0 := by
    change W.air (σ 0) = _
    rw [hσ]
    exact (cfRealNearParentRawTangent_reads31 F h x y s ds j l (.inl g)).trans
      (congrArg (fun p : CFRealPointDirection31 K => p.2) E)
  have P := cfOriginalRawPosition_vertex31 U' a
  have D := cfOriginalRawVelocity_vertex31 U' W' a
  rw [Ep] at P
  rw [Ep,Ev] at D
  have P' : point (cfNormalizeAffineRaw31 U') a = cfOriginalRawPoint31 U' a := by
    simpa [cfAffinePoint31] using P
  have D' : tangent (cfNormalizeRawVelocity31 U' W') a = cfOriginalRawTangent31 W' a := by
    simpa [cfAffineVelocity31] using D
  exact ⟨P'.trans (by cases a <;> rfl),D'.trans (by cases a <;> rfl)⟩

#print axioms cfRealNearOutsideGauge_read31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
