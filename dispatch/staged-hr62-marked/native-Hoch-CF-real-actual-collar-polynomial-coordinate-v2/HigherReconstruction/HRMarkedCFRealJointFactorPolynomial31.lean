import HigherReconstruction.HRMarkedCFRealJointRegularizedPair31
import Mathlib.Algebra.MvPolynomial.Eval

/-! Formal polynomial coordinates evaluating to the same original
factor pairs and literal normal directions. Variable positions are
the real and imaginary original labels; their evaluations include
the original fixed-i and real-ground values. Factor velocities are
the actual fixed chart-basis values, not independent variables. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K]
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (h : F.Clean)
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 165000

abbrev CFRealJointPolyVariables31 :=
  (CFRealInnerVertex31 F × Bool) ⊕ ((CFRealOuterVertex31 F × Bool) ⊕ Bool)

abbrev CFRealJointPolynomial31 (K : Type z) [Field K] :=
  MvPolynomial (CFRealJointPolyVariables31 F) K

abbrev CFRealJointPolynomialPair31 (K : Type z) [Field K] :=
  CFRealPointDirection31 (CFRealJointPolynomial31 F K)

def cfRealJointPolyCoordinates31 (t : CFRealJointNormalInput31 (K:=K) F h) :
    CFRealJointPolyVariables31 F → K
  | .inl (v,false) => (cfRealFactorPoint31 (cfRealNearInner31 F h) t.1.1 v).1
  | .inl (v,true) => (cfRealFactorPoint31 (cfRealNearInner31 F h) t.1.1 v).2
  | .inr (.inl (v,false)) => (cfRealFactorPoint31 (cfRealNearOuter31 F h) t.1.2 v).1
  | .inr (.inl (v,true)) => (cfRealFactorPoint31 (cfRealNearOuter31 F h) t.1.2 v).2
  | .inr (.inr false) => t.2.1
  | .inr (.inr true) => t.2.2

def cfRealJointPolyEvaluate31 (t : CFRealJointNormalInput31 (K:=K) F h) :
    CFRealJointPolynomial31 F K →+* K :=
  MvPolynomial.eval (cfRealJointPolyCoordinates31 F h t)

def cfRealJointPolyEvaluatePair31 (t : CFRealJointNormalInput31 (K:=K) F h)
    (p : CFRealJointPolynomialPair31 F K) : CFRealPointDirection31 K :=
  let E := cfRealJointPolyEvaluate31 F h t
  ((E p.1.1,E p.1.2),(E p.2.1,E p.2.2))

def cfRealJointPolyInnerFactorPair31 (j : Option (cfRealNearInner31 F h).Axis)
    (v : CFRealInnerVertex31 F) : CFRealJointPolynomialPair31 F K :=
  let w : K × K := match j with
    | none => 0
    | some j => cfRealFactorVelocity31 (cfRealNearInner31 F h) j v
  ((MvPolynomial.X (.inl (v,false)),MvPolynomial.X (.inl (v,true))),
    (MvPolynomial.C w.1,MvPolynomial.C w.2))

def cfRealJointPolyOuterFactorPair31 (j : Option (cfRealNearOuter31 F h).Axis)
    (v : CFRealOuterVertex31 F) : CFRealJointPolynomialPair31 F K :=
  let w : K × K := match j with
    | none => 0
    | some j => cfRealFactorVelocity31 (cfRealNearOuter31 F h) j v
  ((MvPolynomial.X (.inr (.inl (v,false))),MvPolynomial.X (.inr (.inl (v,true)))),
    (MvPolynomial.C w.1,MvPolynomial.C w.2))

theorem cfRealJointPolyInnerFactorPair_read31 (t : CFRealJointNormalInput31 (K:=K) F h)
    (j : Option (cfRealNearInner31 F h).Axis) (v : CFRealInnerVertex31 F) :
    cfRealJointPolyEvaluatePair31 F h t (cfRealJointPolyInnerFactorPair31 (K:=K) F h j v) =
      cfRealFactorDirectionalPair31 (cfRealNearInner31 F h) t.1.1 j v := by
  cases j <;> simp [cfRealJointPolyEvaluatePair31,cfRealJointPolyInnerFactorPair31,
    cfRealJointPolyEvaluate31,cfRealJointPolyCoordinates31,cfRealFactorDirectionalPair31]

theorem cfRealJointPolyOuterFactorPair_read31 (t : CFRealJointNormalInput31 (K:=K) F h)
    (j : Option (cfRealNearOuter31 F h).Axis) (v : CFRealOuterVertex31 F) :
    cfRealJointPolyEvaluatePair31 F h t (cfRealJointPolyOuterFactorPair31 (K:=K) F h j v) =
      cfRealFactorDirectionalPair31 (cfRealNearOuter31 F h) t.1.2 j v := by
  cases j <;> simp [cfRealJointPolyEvaluatePair31,cfRealJointPolyOuterFactorPair31,
    cfRealJointPolyEvaluate31,cfRealJointPolyCoordinates31,cfRealFactorDirectionalPair31]

#print axioms cfRealJointPolyInnerFactorPair_read31
#print axioms cfRealJointPolyOuterFactorPair_read31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
