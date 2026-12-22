import HigherReconstruction.HRMarkedCFRealGroundCollarCoordinates31

/-! The actual normal and marked-ground directions on the two
consecutive real labels yield the Jacobian of (t,s)↦(t,t+s).
This matrix is the actual read of the original tangent, before
reordering the normal to the front. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K]
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 140000

omit [LinearOrder K] in
def cfRealGroundCollarJet31 (dt ds : K) (i : Fin 2) : K := dt + ds*(i.val:K)

omit [LinearOrder K] in
def cfRealGroundCollarJacobian31 (K : Type z) [Field K] : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun i j => cfRealGroundCollarJet31 (if j=0 then 1 else 0) (if j=1 then 1 else 0) i

omit [LinearOrder K] in
theorem cfRealGroundCollarJacobian_det31 :
    (cfRealGroundCollarJacobian31 K).det = 1 := by
  rw [Matrix.det_fin_two]
  norm_num [cfRealGroundCollarJacobian31,cfRealGroundCollarJet31]

variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (h : F.Clean)
  (x : (cfRealNearInner31 F h).X (K:=K)) (y : (cfRealNearOuter31 F h).X (K:=K))

theorem cfRealGroundCollarVelocity31 (ha : F.aerials.card=0) (s ds : K)
    (l : Option (cfRealNearOuter31 F h).Axis) (i : Fin 2) :
    (cfRealNearDirectionPair31 F h x y s ds none l (.inr (cfRealGroundCollarLabel31 F h ha i))).2.1 =
      cfRealGroundCollarJet31
        (cfRealFactorDirectionalPair31 (cfRealNearOuter31 F h) y l
          (cfRealOuterMark31 F (cfActualRealFaceLabels31 F))).2.1 ds i := by
  let j := cfRealGroundCollarIndex31 F h ha i
  let q := cfRealFactorDirectionalPair31 (cfRealNearOuter31 F h) y l
    (cfRealOuterMark31 F (cfActualRealFaceLabels31 F))
  have hp : cfRealFactorDirectionalPair31 (cfRealNearInner31 F h) x none (.inr j) =
      (((i.val:K),0),0) := by
    exact congrArg (fun p : K × K => (p,(0:K × K)))
      (cfRealFactorGroundPoint_noAerial31 (cfRealNearInner31 F h) ha x j)
  have ht : cfRealInsertionTag31 F (cfActualRealFaceLabels31 F)
      (.inr (cfRealGroundCollarLabel31 F h ha i)) = .inl (.inr j) :=
    cfRealActualInnerGroundTag31 F j
  unfold cfRealNearDirectionPair31 cfRealInsertPair31
  rw [ht]
  change (cfRealApplyAffinePair31 q.1.1 s q.2.1 ds
    (cfRealFactorDirectionalPair31 (cfRealNearInner31 F h) x none (.inr j))).2.1 =
    cfRealGroundCollarJet31 q.2.1 ds i
  rw [hp]
  simp [cfRealApplyAffinePair31,cfAffineVelocity31,cfRealGroundCollarJet31]

#print axioms cfRealGroundCollarJacobian_det31
#print axioms cfRealGroundCollarVelocity31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
