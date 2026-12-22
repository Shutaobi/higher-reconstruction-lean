import D5ActualOriginalKMExtendedMoment
import D5GeoKMUniversalResidualPivot
import Mathlib.Tactic.FinCases

/-! The exact four adjacent simple-root walls in the genuine original
Cartan parameter ring. In the old V chart the original factors are
v+b_r, so the common V ratio on the j-wall is minus b_j. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal UniversalResidual
open GenericDoubleRoot Weyl Singular HROriginalKMOriginalCartanBase HROriginalKMOriginalWireArcScalarSquare
universe u
variable (K : Type u) [Field K]

def actualKMChainSimpleWallEquation (j : Fin 4) : OriginalParameters K :=
  MvPolynomial.X j.castSucc - MvPolynomial.X j.succ

theorem actualKMChainSimpleWallEquation_moment (j : Fin 4) :
    actualKMChainSimpleWallEquation K j = originalKMExtendedMoment K (some j.castSucc) := by
  fin_cases j <;> rfl

def actualKMChainSimpleWallIdeal (j : Fin 4) : Ideal (OriginalParameters K) :=
  Ideal.span ({actualKMChainSimpleWallEquation K j} : Set (OriginalParameters K))

abbrev ActualKMChainSimpleWallBase (j : Fin 4) :=
  OriginalParameters K ⧸ actualKMChainSimpleWallIdeal K j

def actualKMChainSimpleWallRead (j : Fin 4) : OriginalParameters K →+* ActualKMChainSimpleWallBase K j :=
  Ideal.Quotient.mk (actualKMChainSimpleWallIdeal K j)

theorem actualKMChainSimpleWall_adjacent (j : Fin 4) :
    actualKMChainSimpleWallRead K j (MvPolynomial.X j.castSucc) =
      actualKMChainSimpleWallRead K j (MvPolynomial.X j.succ) := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  change Ideal.Quotient.mk (actualKMChainSimpleWallIdeal K j) (actualKMChainSimpleWallEquation K j) = 0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

def actualKMChainSimpleWallCartanVariable (j : Fin 4) :
    Option (Fin 5) → Polynomial (ActualKMChainSimpleWallBase K j)
  | none => -Polynomial.C (actualKMChainSimpleWallRead K j (MvPolynomial.X j.castSucc))
  | some a => Polynomial.C (actualKMChainSimpleWallRead K j (MvPolynomial.X a))

def actualKMChainSimpleWallCoeff (j : Fin 4) :
    W4Universal.Cartan K →+* Polynomial (ActualKMChainSimpleWallBase K j) :=
  MvPolynomial.eval₂Hom
    (Polynomial.C.comp ((actualKMChainSimpleWallRead K j).comp (MvPolynomial.C : K →+* OriginalParameters K)))
    (actualKMChainSimpleWallCartanVariable K j)

theorem actualKMChainSimpleWallCoeff_X (j : Fin 4) (a : Option (Fin 5)) :
    actualKMChainSimpleWallCoeff K j (MvPolynomial.X a) = actualKMChainSimpleWallCartanVariable K j a := by
  simp only [actualKMChainSimpleWallCoeff, MvPolynomial.eval₂Hom_X']

theorem actualKMChainSimpleWallCoeff_left_factor (j : Fin 4) :
    actualKMChainSimpleWallCoeff K j (ell K j.castSucc) = 0 := by
  change actualKMChainSimpleWallCoeff K j (MvPolynomial.X none + MvPolynomial.X (some j.castSucc)) = 0
  rw [map_add, actualKMChainSimpleWallCoeff_X K j none, actualKMChainSimpleWallCoeff_X K j (some j.castSucc)]
  exact neg_add_cancel _

theorem actualKMChainSimpleWallCoeff_right_factor (j : Fin 4) :
    actualKMChainSimpleWallCoeff K j (ell K j.succ) = 0 := by
  change actualKMChainSimpleWallCoeff K j (MvPolynomial.X none + MvPolynomial.X (some j.succ)) = 0
  rw [map_add, actualKMChainSimpleWallCoeff_X K j none, actualKMChainSimpleWallCoeff_X K j (some j.succ)]
  change -Polynomial.C (actualKMChainSimpleWallRead K j (MvPolynomial.X j.castSucc)) +
    Polynomial.C (actualKMChainSimpleWallRead K j (MvPolynomial.X j.succ)) = 0
  rw [actualKMChainSimpleWall_adjacent K j, neg_add_cancel]

#print axioms actualKMChainSimpleWallEquation_moment
#print axioms actualKMChainSimpleWall_adjacent
#print axioms actualKMChainSimpleWallCoeff_X
#print axioms actualKMChainSimpleWallCoeff_left_factor
#print axioms actualKMChainSimpleWallCoeff_right_factor
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
