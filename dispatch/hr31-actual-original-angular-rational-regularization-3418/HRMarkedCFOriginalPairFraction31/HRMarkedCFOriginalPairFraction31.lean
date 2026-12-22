import HigherReconstruction.HRMarkedCFRealOriginalInsertionPairs31
import HigherReconstruction.HRMarkedCFOriginalNoPole31

/-! Literal direct minus reflected propagator over the product of its
two actual squared radii. Numerator and denominator use only
polynomial operations on the same two original point/velocity pairs. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical
universe z
variable {K : Type z} [Field K]
set_option maxHeartbeats 1000000

def cfRealPairSkew31 (u v : K × K) : K := u.1*v.2-u.2*v.1

def cfRealPairAngularNum31 (p q : CFRealPointDirection31 K) : K :=
  cfRealPairSkew31 (q.1-p.1) (q.2-p.2) * radius (q.1-bar p.1) -
    radius (q.1-p.1) * cfRealPairSkew31 (q.1-bar p.1) (q.2-bar p.2)

def cfRealPairAngularDen31 (p q : CFRealPointDirection31 K) : K :=
  radius (q.1-p.1) * radius (q.1-bar p.1)

theorem cfRealPairAngular_fraction31 (p q : CFRealPointDirection31 K)
    (h : radius (q.1-p.1) ≠ 0 ∧ radius (q.1-bar p.1) ≠ 0) :
    cfRealAmbientProp31 p.1 q.1 p.2 q.2 =
      cfRealPairAngularNum31 p q / cfRealPairAngularDen31 p q := by
  unfold cfRealAmbientProp31 dArg cfRealPairAngularNum31 cfRealPairAngularDen31 cfRealPairSkew31
  exact div_sub_div _ _ h.1 h.2

variable [LinearOrder K] [IsStrictOrderedRing K]

theorem cfRealPairAngularDen_pos31 (p q : CFRealPointDirection31 K)
    (h : radius (q.1-p.1) ≠ 0 ∧ radius (q.1-bar p.1) ≠ 0) :
    0 < cfRealPairAngularDen31 p q := by
  have h₀ (v : K × K) (hv : radius v ≠ 0) : 0 < radius v :=
    lt_of_le_of_ne (add_nonneg (mul_self_nonneg v.1) (mul_self_nonneg v.2)) hv.symm
  exact mul_pos (h₀ _ h.1) (h₀ _ h.2)

#print axioms cfRealPairAngular_fraction31
#print axioms cfRealPairAngularDen_pos31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
