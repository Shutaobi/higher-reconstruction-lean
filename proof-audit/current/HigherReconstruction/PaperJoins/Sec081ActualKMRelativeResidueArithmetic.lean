import HROriginalKMOriginalArcSixthPolynomial
import D5GeoKMUniversalResidualRatioValues
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring

/-! Relative residue arithmetic for the literal KM D5 resolution.  The
first V and U incidence substitutions have Jacobian determinant B and A
respectively, precisely their strict-transform equation factors.  The
second V normalization is triangular with determinant one.  On every
actual residual pivot the residue denominator x' is exactly the Jacobian
determinant in the orientation (x',U)/(p,q).  The sixth chart's original H
is invertible on the *actual specialized* PuH open.

These are polynomial identities, not a definition or proof of a derived
upper-shriek functor.  They are the chart computations needed by the
standard residue/adjunction construction of the relative canonical form. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
universe u
variable {R : Type u} [CommRing R]

/-- X = u B + P(Z), Y = B + S(Z), Z unchanged, ordered u,B,Z. -/
theorem actualKMFirstVResidueJacobian81 (u₀ B Pz Sz : R) :
    Matrix.det !![B, u₀, Pz; 0, 1, Sz; 0, 0, 1] = B := by
  simp [Matrix.det_fin_three]

/-- X = A + P(Z), Y = v A + S(Z), Z unchanged, ordered A,v,Z. -/
theorem actualKMFirstUResidueJacobian81 (v₀ A Pz Sz : R) :
    Matrix.det !![1, 0, Pz; v₀, A, Sz; 0, 0, 1] = A := by
  simp [Matrix.det_fin_three]

/-- U unchanged, x' = B + 2G(U,Z), y' = Z + U². -/
theorem actualKMFirstVNormalizedResidueJacobian81 (u₀ Gu Gz : R) :
    Matrix.det !![1, 0, 0; 2*Gu, 1, 2*Gz; 2*u₀, 0, 1] = 1 := by
  simp [Matrix.det_fin_three]

open UniversalResidual W4Universal

variable (K : Type u) [Field K]
local instance actualResidualPivotJacobianRing81 (r : Fin 5) : CommRing (EAt K r) :=
  Ideal.Quotient.commRing (pivotAtIdeal K r)

/-- The actual pivot equation is U = p q - b_r and its x' coordinate is
-2 p L(U), with L=prefixAt.  Whatever the value d=L'(U), the full chain
rule determinant d(x',U)/d(p,q) equals the very same oldXAt denominator.
Thus dx'∧dU/x' pulls back to dp∧dq, with no residual root denominator. -/
theorem actualKMResidualPivotResidueJacobian81 (r : Fin 5) (d : EAt K r) :
    Matrix.det !![-(2*(eAtCoeff K r (prefixAt K r) + pAt K r * qAt K r * d)),
      -(2*pAt K r*pAt K r*d); qAt K r, pAt K r] = oldXAt K r := by
  rw [Matrix.det_fin_two_of, oldXAt]
  ring

open GenericDoubleRoot Weyl Singular
open HROriginalKMSixthArcPolynomial HROriginalKMSixthPuHPolynomial

local instance actualOldSixthJacobianCartan81 :
    Algebra (OriginalSixthBase K) (OldUBase K) := (oldUSixthBScalar K).toAlgebra

def actualSixthArcResidueH81 (c : K) : OriginalSixthArcPolynomial K :=
  originalSixthArcSpecialize K c (oldUBase_polynomial_over_originalB K (oldUH K))

local instance actualSixthArcResidueOpenRing81 (c : K) :
    CommRing (OriginalSixthArcPolynomialOpen K c) :=
  inferInstanceAs (CommRing (Localization.Away (originalSixthArcPuH K c)))

/-- On the literal sixth smooth first-arc chart, the derivative with
respect to A of A H+2(P+vQ) is a unit, since H divides the exact chosen
PuH localization denominator.  No replacement principal open is used. -/
theorem actualSixthArcResidueH_isUnit81 (c : K) :
    IsUnit (algebraMap (OriginalSixthArcPolynomial K) (OriginalSixthArcPolynomialOpen K c)
      (actualSixthArcResidueH81 K c)) := by
  let E := oldUBase_polynomial_over_originalB K
  let P := originalSixthArcSpecialize K c (E (oldUPu K))
  have h : originalSixthArcPuH K c = P * actualSixthArcResidueH81 K c := by
    change originalSixthArcSpecialize K c (E (oldUPu K * oldUH K)) =
      originalSixthArcSpecialize K c (E (oldUPu K)) *
        originalSixthArcSpecialize K c (E (oldUH K))
    rw [map_mul, map_mul]
  exact IsLocalization.Away.isUnit_of_dvd (S := OriginalSixthArcPolynomialOpen K c)
    (originalSixthArcPuH K c) ⟨P, h.trans (mul_comm _ _)⟩

#print axioms actualKMFirstVResidueJacobian81
#print axioms actualKMFirstUResidueJacobian81
#print axioms actualKMFirstVNormalizedResidueJacobian81
#print axioms actualKMResidualPivotResidueJacobian81
#print axioms actualSixthArcResidueH_isUnit81
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
