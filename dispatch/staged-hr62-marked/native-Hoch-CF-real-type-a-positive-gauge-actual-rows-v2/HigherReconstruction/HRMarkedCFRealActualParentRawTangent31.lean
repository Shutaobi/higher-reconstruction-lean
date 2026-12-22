import HigherReconstruction.HRMarkedCFRealActualNearOriginalPairs31
import HigherReconstruction.HRMarkedCFRealActualParentConfNear31
import HigherReconstruction.HRMarkedCFAffineRawOriginalRow31

/-! The genuine near-boundary parent Conf⁺ point and its raw tangent
are the exact same labelled points/directions used by the CF angle
read, including real ground tangent directions. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (h : F.Clean)
  (x : (cfRealNearInner31 F h).X (K:=K)) (y : (cfRealNearOuter31 F h).X (K:=K))
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000

omit [IsStrictOrderedRing K] in
def cfRealNearParentRawTangent31 (s ds : K) (j : Option (cfRealNearInner31 F h).Axis)
    (l : Option (cfRealNearOuter31 F h).Axis) : CFOriginalRawVelocity31 K b m where
  air := fun i => (cfRealNearDirectionPair31 F h x y s ds j l (.inl i)).2
  ground := fun i => (cfRealNearDirectionPair31 F h x y s ds j l (.inr i)).2.1

omit [IsStrictOrderedRing K] in
theorem cfRealNearParentRawTangent_reads31 (s ds : K) (j : Option (cfRealNearInner31 F h).Axis)
    (l : Option (cfRealNearOuter31 F h).Axis) (v : Vertex b m) :
    cfOriginalRawTangent31 (cfRealNearParentRawTangent31 F h x y s ds j l) v =
      (cfRealNearDirectionPair31 F h x y s ds j l v).2 := by
  cases v with
  | inl i => rfl
  | inr i =>
    apply Prod.ext
    · rfl
    · exact (cfRealNearDirectionPair_ground31 F h x y s ds j l i).2.symm

theorem cfRealNearParentRawPoint_reads31 (s ds : K) (j : Option (cfRealNearInner31 F h).Axis)
    (l : Option (cfRealNearOuter31 F h).Axis) (hs : 0<s)
    (gaps : cfRealActualRawGaps31 (cfRealNearInner31 F h) (cfRealNearOuter31 F h)
      x y (cfRealExactGroundMark31 F) s) (v : Vertex b m) :
    cfOriginalRawPoint31 (cfRealActualNearConfig31 F h x y s hs gaps) v =
      (cfRealNearDirectionPair31 F h x y s ds j l v).1 := by
  cases v with
  | inl i => exact (cfRealNearDirectionPair_point31 F h x y s ds j l (.inl i)).symm
  | inr i =>
    apply Prod.ext
    · change (cfRealNearParentPoint31 F h x y s (.inr i)).1 =
        (cfRealNearDirectionPair31 F h x y s ds j l (.inr i)).1.1
      exact congrArg (fun p : K × K => p.1)
        (cfRealNearDirectionPair_point31 F h x y s ds j l (.inr i)).symm
    · exact (cfRealNearDirectionPair_ground31 F h x y s ds j l i).1.symm

#print axioms cfRealNearParentRawTangent_reads31
#print axioms cfRealNearParentRawPoint_reads31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
