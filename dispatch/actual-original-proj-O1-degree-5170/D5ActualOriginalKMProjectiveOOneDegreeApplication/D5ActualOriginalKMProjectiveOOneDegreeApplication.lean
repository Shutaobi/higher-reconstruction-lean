import D5ActualOriginalKMComponentFactorDegreeRead

/-! Phase-I invocation of the genuine standard Proj degree theorem.
The external rule identifies degree of f^*O(1) with the degree of
the one affine polynomial defining f on the chosen standard chart.
Its hypotheses are discharged here for the exact original maps;
the Lean natDegree certificate alone is not this external theorem.

Provenance: Stacks 01NE (Proj represents generating sections of an
invertible sheaf), 01NH (separatedness), 01RE (schematic density).
Use [s^n : s^n p(t/s)] in the selected source/target coordinates. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
open HROriginalKMMarkedP1
open GenericDoubleRoot Weyl Singular
universe u
variable (K : Type u) [Field K]

def ActualStandardP1OOneDegreeRule (degree : (markedP1 K ⟶ markedP1 K) → ℤ) : Prop :=
  ∀ (f : markedP1 K ⟶ markedP1 K) (b b' : Bool) (p : Polynomial K),
    lineInclude K b ≫ f =
      lineTestChart (MvPolynomial.C : K →+* LineAffineRing K) (closedOrdinaryPolynomialToLine K p) ≫
        lineInclude K b' →
    degree f = (p.natDegree : ℤ)

variable [CharZero K] (c i : K) (hi : i ^ 2 = -1)

theorem actualKMComponentOOneDegree_from_named_Proj_rule
    (degree : (markedP1 K ⟶ markedP1 K) → ℤ) (standard : ActualStandardP1OOneDegreeRule K degree)
    (j a : Option (Fin 4)) :
    degree (actualKMComponentFactorProjection K c i hi j a) = (actualKMExpectedRawFactorDegree j a : ℤ) :=
  (standard (actualKMComponentFactorProjection K c i hi j a) (actualKMComponentChosenSide a) _
    (actualKMComponentFactorPolynomial K c i hi j a) (actualKMComponentFactorProjection_affine_read K c i hi j a)).trans
    (congrArg Int.ofNat (actualKMComponentFactorPolynomial_degree K c i hi j a))

#print axioms actualKMComponentOOneDegree_from_named_Proj_rule
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
end
