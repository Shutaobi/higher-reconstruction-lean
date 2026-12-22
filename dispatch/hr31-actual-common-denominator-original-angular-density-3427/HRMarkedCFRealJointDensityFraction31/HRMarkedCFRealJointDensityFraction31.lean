import HigherReconstruction.HRMarkedCFRealJointRegularizedPair31

/-! Clear the denominators of the actual regularized CF matrix.
The numerator at each entry multiplies all the other denominators;
it is not defined by division or by a second density. Its finite
determinant gives the original chart density with an explicit
nonzero denominator. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped BigOperators Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K]
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (h : F.Clean)
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 165000

abbrev CFRealJointAngularIndex31 := CFRealActualNearAxis31 F h × CFRealActualNearAxis31 F h

def cfRealActualJointAngularNumerator31 (t : CFRealJointNormalInput31 (K:=K) F h)
    (a : CFRealJointAngularIndex31 F h) : K :=
  let P := cfRealActualJointRegularizedPair31 F h t a.1 a.2
  cfRealPairAngularNum31 P.1 P.2

def cfRealActualJointAngularDenominator31 (t : CFRealJointNormalInput31 (K:=K) F h)
    (a : CFRealJointAngularIndex31 F h) : K :=
  let P := cfRealActualJointRegularizedPair31 F h t a.1 a.2
  cfRealPairAngularDen31 P.1 P.2

def cfRealActualJointCommonDen31 (t : CFRealJointNormalInput31 (K:=K) F h) : K :=
  ∏ a : CFRealJointAngularIndex31 F h, cfRealActualJointAngularDenominator31 F h t a

def cfRealActualJointScaledNumerator31 (t : CFRealJointNormalInput31 (K:=K) F h) :
    Matrix (CFRealActualNearAxis31 F h) (CFRealActualNearAxis31 F h) K :=
  Matrix.of fun i j =>
    cfRealActualJointAngularNumerator31 F h t (i,j) *
      ∏ a ∈ (Finset.univ : Finset (CFRealJointAngularIndex31 F h)).erase (i,j),
        cfRealActualJointAngularDenominator31 F h t a

def CFRealActualJointAngularSafe31 (t : CFRealJointNormalInput31 (K:=K) F h) : Prop :=
  ∀ i j : CFRealActualNearAxis31 F h,
    let p := (cfRealActualJointRegularizedPair31 F h t i j).1
    let q := (cfRealActualJointRegularizedPair31 F h t i j).2
    radius (q.1-p.1) ≠ 0 ∧ radius (q.1-bar p.1) ≠ 0

theorem cfRealActualJointAngularDen_neZero31 (t : CFRealJointNormalInput31 (K:=K) F h)
    (hs : CFRealActualJointAngularSafe31 F h t) (a : CFRealJointAngularIndex31 F h) :
    cfRealActualJointAngularDenominator31 F h t a ≠ 0 :=
  mul_ne_zero (hs a.1 a.2).1 (hs a.1 a.2).2

theorem cfRealActualJointCommonDen_neZero31 (t : CFRealJointNormalInput31 (K:=K) F h)
    (hs : CFRealActualJointAngularSafe31 F h t) : cfRealActualJointCommonDen31 F h t ≠ 0 := by
  unfold cfRealActualJointCommonDen31
  exact Finset.prod_ne_zero_iff.mpr (fun a _ => cfRealActualJointAngularDen_neZero31 F h t hs a)

theorem cfRealActualJointScaledNumerator_eq31 (t : CFRealJointNormalInput31 (K:=K) F h)
    (hs : CFRealActualJointAngularSafe31 F h t) :
    cfRealActualJointScaledNumerator31 F h t =
      cfRealActualJointCommonDen31 F h t • cfRealActualJointRegularizedMatrix31 F h t := by
  apply Matrix.ext
  intro i j
  let p := (cfRealActualJointRegularizedPair31 F h t i j).1
  let q := (cfRealActualJointRegularizedPair31 F h t i j).2
  let num := cfRealActualJointAngularNumerator31 F h t (i,j)
  let den := cfRealActualJointAngularDenominator31 F h t (i,j)
  let rest := ∏ a ∈ (Finset.univ : Finset (CFRealJointAngularIndex31 F h)).erase (i,j),
    cfRealActualJointAngularDenominator31 F h t a
  have d : den * rest = cfRealActualJointCommonDen31 F h t :=
    Finset.mul_prod_erase Finset.univ (cfRealActualJointAngularDenominator31 F h t) (Finset.mem_univ (i,j))
  have frac : cfRealAmbientProp31 p.1 q.1 p.2 q.2 = num/den :=
    cfRealPairAngular_fraction31 p q (hs i j)
  change num * rest = cfRealActualJointCommonDen31 F h t * cfRealAmbientProp31 p.1 q.1 p.2 q.2
  rw [frac,← d]
  calc
    num * rest = (num/den) * den * rest := by
      rw [div_mul_cancel₀ _ (cfRealActualJointAngularDen_neZero31 F h t hs (i,j))]
    _ = den * rest * (num/den) := by ring

theorem cfRealActualJointRegularized_detFraction31 (t : CFRealJointNormalInput31 (K:=K) F h)
    (hs : CFRealActualJointAngularSafe31 F h t) :
    (cfRealActualJointRegularizedMatrix31 F h t).det =
      (cfRealActualJointScaledNumerator31 F h t).det /
        (cfRealActualJointCommonDen31 F h t)^Fintype.card (CFRealActualNearAxis31 F h) := by
  apply (eq_div_iff (pow_ne_zero _ (cfRealActualJointCommonDen_neZero31 F h t hs))).mpr
  rw [cfRealActualJointScaledNumerator_eq31 F h t hs,Matrix.det_smul,mul_comm]

variable [IsStrictOrderedRing K]

theorem cfRealActualJointRegularized_zeroSafe31
    (x : (cfRealNearInner31 F h).X (K:=K)) (y : (cfRealNearOuter31 F h).X (K:=K)) :
    CFRealActualJointAngularSafe31 F h ((x,y),(0,0)) :=
  fun i j => cfRealActualJointRegularized_noPole31 F h x y i j

#print axioms cfRealActualJointCommonDen_neZero31
#print axioms cfRealActualJointScaledNumerator_eq31
#print axioms cfRealActualJointRegularized_detFraction31
#print axioms cfRealActualJointRegularized_zeroSafe31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
