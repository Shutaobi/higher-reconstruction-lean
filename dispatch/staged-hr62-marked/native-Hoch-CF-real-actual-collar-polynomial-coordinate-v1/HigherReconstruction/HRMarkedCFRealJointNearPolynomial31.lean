import HigherReconstruction.HRMarkedCFRealJointFactorPolynomial31

/-! Compose the actual original affine insertion in the polynomial
algebra. Evaluation proves that the same positive collar and its
original regularized angular pairs are given by polynomial
coordinates in the true two factors and normal variables. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K]
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (h : F.Clean)
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 165000

def cfRealJointPolyAffinePair31 (a s da ds : CFRealJointPolynomial31 F K)
    (p : CFRealJointPolynomialPair31 F K) : CFRealJointPolynomialPair31 F K :=
  ((a+s*p.1.1,s*p.1.2),(da+ds*p.1.1+s*p.2.1,ds*p.1.2+s*p.2.2))

theorem cfRealJointPolyAffinePair_read31 (t : CFRealJointNormalInput31 (K:=K) F h)
    (a s da ds : CFRealJointPolynomial31 F K) (p : CFRealJointPolynomialPair31 F K) :
    let E := cfRealJointPolyEvaluate31 F h t
    cfRealJointPolyEvaluatePair31 F h t (cfRealJointPolyAffinePair31 F a s da ds p) =
      cfRealApplyAffinePair31 (E a) (E s) (E da) (E ds) (cfRealJointPolyEvaluatePair31 F h t p) := by
  simp only [cfRealJointPolyEvaluatePair31,cfRealJointPolyAffinePair31,
    cfRealApplyAffinePair31,cfAffinePoint31,cfAffineVelocity31,map_add,map_mul]

def cfRealJointPolyNearParent31 (j : Option (cfRealNearInner31 F h).Axis)
    (l : Option (cfRealNearOuter31 F h).Axis) (v : Vertex b m) : CFRealJointPolynomialPair31 F K :=
  let P := cfRealJointPolyInnerFactorPair31 (K:=K) F h j
  let Q := cfRealJointPolyOuterFactorPair31 (K:=K) F h l
  let g := Q (cfRealOuterMark31 F (cfActualRealFaceLabels31 F))
  match cfRealInsertionTag31 F (cfActualRealFaceLabels31 F) v with
  | .inl i => cfRealJointPolyAffinePair31 F g.1.1 (MvPolynomial.X (.inr (.inr false))) g.2.1
      (MvPolynomial.X (.inr (.inr true))) (P i)
  | .inr i => Q i

theorem cfRealJointPolyNearParent_read31 (t : CFRealJointNormalInput31 (K:=K) F h)
    (j : Option (cfRealNearInner31 F h).Axis) (l : Option (cfRealNearOuter31 F h).Axis) (v : Vertex b m) :
    cfRealJointPolyEvaluatePair31 F h t (cfRealJointPolyNearParent31 F h j l v) =
      cfRealNearDirectionPair31 F h t.1.1 t.1.2 t.2.1 t.2.2 j l v := by
  let o := cfRealOuterMark31 F (cfActualRealFaceLabels31 F)
  let Q := cfRealJointPolyOuterFactorPair31 (K:=K) F h l o
  let E := cfRealJointPolyEvaluate31 F h t
  have hg := cfRealJointPolyOuterFactorPair_read31 F h t l o
  have hp : E Q.1.1 = (cfRealFactorDirectionalPair31 (cfRealNearOuter31 F h) t.1.2 l o).1.1 :=
    congrArg (fun p : CFRealPointDirection31 K => p.1.1) hg
  have hv : E Q.2.1 = (cfRealFactorDirectionalPair31 (cfRealNearOuter31 F h) t.1.2 l o).2.1 :=
    congrArg (fun p : CFRealPointDirection31 K => p.2.1) hg
  have hs : E (MvPolynomial.X (.inr (.inr false))) = t.2.1 := by
    simp [E,cfRealJointPolyEvaluate31,cfRealJointPolyCoordinates31]
  have hd : E (MvPolynomial.X (.inr (.inr true))) = t.2.2 := by
    simp [E,cfRealJointPolyEvaluate31,cfRealJointPolyCoordinates31]
  unfold cfRealJointPolyNearParent31 cfRealNearDirectionPair31 cfRealInsertPair31
  cases e : cfRealInsertionTag31 F (cfActualRealFaceLabels31 F) v with
  | inl i =>
    simp only [Sum.elim_inl]
    change cfRealJointPolyEvaluatePair31 F h t
      (cfRealJointPolyAffinePair31 F Q.1.1 (MvPolynomial.X (.inr (.inr false))) Q.2.1
        (MvPolynomial.X (.inr (.inr true))) (cfRealJointPolyInnerFactorPair31 F h j i)) = _
    rw [cfRealJointPolyAffinePair_read31 F h t]
    change cfRealApplyAffinePair31 (E Q.1.1) (E (MvPolynomial.X (.inr (.inr false)))) (E Q.2.1)
      (E (MvPolynomial.X (.inr (.inr true))))
      (cfRealJointPolyEvaluatePair31 F h t (cfRealJointPolyInnerFactorPair31 F h j i)) = _
    rw [hp,hv,hs,hd,cfRealJointPolyInnerFactorPair_read31]
  | inr i =>
    simp only [Sum.elim_inr]
    exact cfRealJointPolyOuterFactorPair_read31 F h t l i

#print axioms cfRealJointPolyAffinePair_read31
#print axioms cfRealJointPolyNearParent_read31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
