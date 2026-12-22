import D5GeoActualCBHTraceEquationTransport

/-! Exact coordinate conversion between the printed trace equation
and the homogenized Boddington shape at zero trace. This is an
identity of polynomials over the literal trace ring. It does not
assert that the three elements satisfy the equation in the corner. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5Contact.Formal.Geometry.Weyl
universe u
variable (K : Type u) [Field K] [CharZero K]

local notation "B" => ActualCBHAffineTraceBase K
local notation "P" => MvPolynomial (Fin 3) B

def originalTraceBoddingtonEquation : P :=
  MvPolynomial.X 0 ^ 2 - MvPolynomial.X 2 ^ 2 * MvPolynomial.X 1 +
    MvPolynomial.C (2 * orbitProduct (originalCBHTraceCartanRead K)) * MvPolynomial.X 2 -
    (familyG (originalCBHTraceCartanRead K)).eval₂ MvPolynomial.C (MvPolynomial.X 1)

def originalTraceBoddingtonXYZ (i : K) : P →+* P :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    ![MvPolynomial.C (algebraMap K B i) * MvPolynomial.X 0, MvPolynomial.X 1, -MvPolynomial.X 2]

private theorem readC (i : K) (c : B) :
    originalTraceBoddingtonXYZ K i (MvPolynomial.C c) = MvPolynomial.C c :=
  MvPolynomial.eval₂Hom_C _ _ _

private theorem readX0 (i : K) :
    originalTraceBoddingtonXYZ K i (MvPolynomial.X 0) =
      MvPolynomial.C (algebraMap K B i) * MvPolynomial.X 0 :=
  MvPolynomial.eval₂Hom_X' _ _ _

private theorem readX1 (i : K) :
    originalTraceBoddingtonXYZ K i (MvPolynomial.X 1) = MvPolynomial.X 1 :=
  MvPolynomial.eval₂Hom_X' _ _ _

private theorem readX2 (i : K) :
    originalTraceBoddingtonXYZ K i (MvPolynomial.X 2) = -MvPolynomial.X 2 :=
  MvPolynomial.eval₂Hom_X' _ _ _

private theorem readG (i : K) (g : Polynomial B) :
    originalTraceBoddingtonXYZ K i (g.eval₂ MvPolynomial.C (MvPolynomial.X 1)) =
      g.eval₂ MvPolynomial.C (MvPolynomial.X 1) := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval₂_add, map_add, hp, hq]
  | monomial n c =>
    simp only [Polynomial.eval₂_monomial, map_mul, map_pow, readC, readX1]

theorem originalTraceBoddingtonXYZ_reads_equation (i : K) (hi : i ^ 2 = -1) :
    originalTraceBoddingtonXYZ K i (originalCBHTraceLiteralEquation K) =
      -(originalTraceBoddingtonEquation K) := by
  have hiB : (algebraMap K B i) ^ 2 = -1 := by rw [← map_pow, hi, map_neg, map_one]
  have hiP : (MvPolynomial.C (algebraMap K B i) : P) ^ 2 = -1 := by
    rw [← map_pow, hiB, map_neg, map_one]
  rw [originalCBHTraceLiteralEquation, actualD5DeformationPolynomial_specializes]
  simp only [ActualCartanPolynomialOver, originalTraceBoddingtonEquation, map_add, map_mul,
    map_pow, readC, readX0, readX1, readX2, readG, mul_pow (MvPolynomial.C (algebraMap K B i)), hiP]
  ring

#print axioms originalTraceBoddingtonXYZ_reads_equation
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
