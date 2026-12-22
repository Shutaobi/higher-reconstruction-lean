import D5ActualOriginalKMComponentPolynomialDegrees
import D5ActualOriginalKMFirstRatioOnComponents

/-! Degree matrix of the actual dehomogenized first and residual
ratio polynomials. Here none indexes the fifth geometric component
or the first projective factor, never the affine CBH free vertex.
The normalization subtracts the fifth-column contribution before
passing to the negative determinant convention for 0-Per. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
open GenericDoubleRoot Singular
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

def actualKMRawFactorPolynomialDegree (factor component : Option (Fin 4)) : ℕ :=
  match factor, component with
  | none, none => (closedVActualTranslatedTwo K c i hi (actualOriginalClosedFirstV K c i hi 2)).natDegree
  | none, some a =>
      (closedVActualLeftBranch K c i hi a (actualOriginalClosedFirstV K c i hi a.castSucc)).natDegree
  | some j, none =>
      (closedVActualTranslatedTwo K c i hi (actualOriginalClosedProjectiveRatio K c i hi 2 j)).natDegree
  | some j, some a =>
      (closedVActualLeftBranch K c i hi a (actualOriginalClosedProjectiveRatio K c i hi a.castSucc j)).natDegree

def actualKMExpectedRawFactorDegree (factor component : Option (Fin 4)) : ℕ :=
  match factor, component with
  | none, none => 1
  | none, some _ => 0
  | some j, none => actualResidualDegreeOnFifth j
  | some j, some a => if j = a then 1 else 0

theorem actualKMRawFactorPolynomialDegree_reads (factor component : Option (Fin 4)) :
    actualKMRawFactorPolynomialDegree K c i hi factor component =
      actualKMExpectedRawFactorDegree factor component := by
  cases factor with
  | none =>
    cases component with
    | none =>
      change (closedVActualTranslatedTwo K c i hi (actualOriginalClosedFirstV K c i hi 2)).natDegree = 1
      rw [(actualOriginalClosedFirstV_fifth K c i hi).1, Polynomial.natDegree_X]
    | some a =>
      change (closedVActualLeftBranch K c i hi a
        (actualOriginalClosedFirstV K c i hi a.castSucc)).natDegree = 0
      rw [(actualOriginalClosedFirstV_chain K c i hi a).1, Polynomial.natDegree_zero]
  | some j =>
    cases component with
    | none => exact (actualOriginalFifthComponent_both_slotDegrees (K := K) c i hi j).1
    | some a => exact (actualOriginalKMChainComponent_both_slotDegrees (K := K) c i hi a j).1

def actualKMNormalizedFactorDegree (factor component : Option (Fin 4)) : ℤ :=
  match factor with
  | none => actualKMRawFactorPolynomialDegree K c i hi none component
  | some j =>
    (actualKMRawFactorPolynomialDegree K c i hi (some j) component : ℤ) -
      (actualResidualDegreeOnFifth j : ℤ) * (actualKMRawFactorPolynomialDegree K c i hi none component : ℤ)

theorem actualKMNormalizedFactorDegree_reads (factor component : Option (Fin 4)) :
    actualKMNormalizedFactorDegree K c i hi factor component = if factor = component then 1 else 0 := by
  cases factor <;> cases component <;> simp [actualKMNormalizedFactorDegree, actualKMRawFactorPolynomialDegree_reads,
    actualKMExpectedRawFactorDegree]

def actualKMPerverseZeroDetDegree (factor component : Option (Fin 4)) : ℤ :=
  -actualKMNormalizedFactorDegree K c i hi factor component

theorem actualKMPerverseZeroDetDegree_reads (factor component : Option (Fin 4)) :
    actualKMPerverseZeroDetDegree K c i hi factor component = if factor = component then -1 else 0 := by
  simp only [actualKMPerverseZeroDetDegree, actualKMNormalizedFactorDegree_reads]
  by_cases h : factor = component <;> simp [h]

theorem actualKMPerverseZeroDetDegree_detects (factor other : Option (Fin 4))
    (h : ∀ component, actualKMPerverseZeroDetDegree K c i hi factor component =
      actualKMPerverseZeroDetDegree K c i hi other component) :
    factor = other := by
  by_contra ne
  have onOwn := h factor
  rw [actualKMPerverseZeroDetDegree_reads, actualKMPerverseZeroDetDegree_reads, if_pos rfl,
    if_neg (Ne.symm ne)] at onOwn
  norm_num at onOwn

#print axioms actualKMRawFactorPolynomialDegree_reads
#print axioms actualKMNormalizedFactorDegree_reads
#print axioms actualKMPerverseZeroDetDegree_reads
#print axioms actualKMPerverseZeroDetDegree_detects
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
end
