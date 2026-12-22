import D5ActualOriginalKMProjectiveOOneDegreeApplication

/-! Apply the actual O(1) degree inputs before normalization. The
combination is the degree of F_j tensor F_*^(-d_j) by additivity;
the minus sign is the dual determinant convention, not an orientation
change of the selected component parametrizations. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
open HROriginalKMMarkedP1 GenericDoubleRoot Weyl Singular
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

def actualKMNormalizedOOneDegree (degree : (markedP1 K ⟶ markedP1 K) → ℤ)
    (factor component : Option (Fin 4)) : ℤ :=
  match factor with
  | none => degree (actualKMComponentFactorProjection K c i hi none component)
  | some j =>
    degree (actualKMComponentFactorProjection K c i hi (some j) component) -
      (actualResidualDegreeOnFifth j : ℤ) * degree (actualKMComponentFactorProjection K c i hi none component)

theorem actualKMNormalizedOOneDegree_reads
    (degree : (markedP1 K ⟶ markedP1 K) → ℤ) (standard : ActualStandardP1OOneDegreeRule K degree)
    (factor component : Option (Fin 4)) :
    actualKMNormalizedOOneDegree K c i hi degree factor component =
      actualKMNormalizedFactorDegree K c i hi factor component := by
  have h (f : Option (Fin 4)) :
      degree (actualKMComponentFactorProjection K c i hi f component) =
        (actualKMRawFactorPolynomialDegree K c i hi f component : ℤ) :=
    (actualKMComponentOOneDegree_from_named_Proj_rule K c i hi degree standard f component).trans
      (congrArg Int.ofNat (actualKMRawFactorPolynomialDegree_reads K c i hi f component).symm)
  cases factor with
  | none => exact h none
  | some j => exact congrArg₂ (fun x y : ℤ => x - (actualResidualDegreeOnFifth j : ℤ) * y)
      (h (some j)) (h none)

theorem actualKMDualNormalizedOOneDegree_reads
    (degree : (markedP1 K ⟶ markedP1 K) → ℤ) (standard : ActualStandardP1OOneDegreeRule K degree)
    (factor component : Option (Fin 4)) :
    -actualKMNormalizedOOneDegree K c i hi degree factor component =
      if factor = component then -1 else 0 := by
  rw [actualKMNormalizedOOneDegree_reads K c i hi degree standard]
  exact actualKMPerverseZeroDetDegree_reads K c i hi factor component

#print axioms actualKMNormalizedOOneDegree_reads
#print axioms actualKMDualNormalizedOOneDegree_reads
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
end
