import D5ActualOriginalKMExtendedMoment
import D5GeoKMUniversalResidualPivot
import Mathlib.Tactic.Ring

/-! The literal plus-spin Cartan wall, separate from all four
adjacent difference walls. No claim about the original wire contraction
or the second, reciprocal, affine piece is made here. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal UniversalResidual
open GenericDoubleRoot Weyl Singular HROriginalKMOriginalCartanBase HROriginalKMOriginalWireArcScalarSquare
universe u
variable (K : Type u) [Field K]

def actualKMSpinPlusWallEquation : OriginalParameters K :=
  MvPolynomial.X (3 : Fin 5) + MvPolynomial.X (4 : Fin 5)

theorem actualKMSpinPlusWallEquation_moment :
    actualKMSpinPlusWallEquation K = originalKMExtendedMoment K (some (4 : Fin 5)) := rfl

def actualKMSpinPlusWallIdeal : Ideal (OriginalParameters K) :=
  Ideal.span ({actualKMSpinPlusWallEquation K} : Set (OriginalParameters K))

abbrev ActualKMSpinPlusWallBase := OriginalParameters K ⧸ actualKMSpinPlusWallIdeal K

def actualKMSpinPlusWallRead : OriginalParameters K →+* ActualKMSpinPlusWallBase K :=
  Ideal.Quotient.mk (actualKMSpinPlusWallIdeal K)

theorem actualKMSpinPlusWall_opposite :
    actualKMSpinPlusWallRead K (MvPolynomial.X (4 : Fin 5)) =
      -actualKMSpinPlusWallRead K (MvPolynomial.X (3 : Fin 5)) := by
  have h : actualKMSpinPlusWallRead K (MvPolynomial.X (3 : Fin 5)) +
      actualKMSpinPlusWallRead K (MvPolynomial.X (4 : Fin 5)) = 0 := by
    rw [← map_add]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp [actualKMSpinPlusWallEquation]))
  calc
    _ = (actualKMSpinPlusWallRead K (MvPolynomial.X (3 : Fin 5)) +
          actualKMSpinPlusWallRead K (MvPolynomial.X (4 : Fin 5))) -
          actualKMSpinPlusWallRead K (MvPolynomial.X (3 : Fin 5)) := by ring
    _ = _ := by rw [h, zero_sub]

def actualKMSpinPlusCartanVariable : Option (Fin 5) → Polynomial (ActualKMSpinPlusWallBase K)
  | none => Polynomial.X
  | some j => Polynomial.C (actualKMSpinPlusWallRead K (MvPolynomial.X j))

def actualKMSpinPlusWallCoeff :
    W4Universal.Cartan K →+* Polynomial (ActualKMSpinPlusWallBase K) :=
  MvPolynomial.eval₂Hom
    (Polynomial.C.comp ((actualKMSpinPlusWallRead K).comp (MvPolynomial.C : K →+* OriginalParameters K)))
    (actualKMSpinPlusCartanVariable K)

theorem actualKMSpinPlusWallCoeff_X (j : Option (Fin 5)) :
    actualKMSpinPlusWallCoeff K (MvPolynomial.X j) = actualKMSpinPlusCartanVariable K j := by
  simp only [actualKMSpinPlusWallCoeff, MvPolynomial.eval₂Hom_X']

theorem actualKMSpinPlusWallCoeff_factor (j : Fin 5) :
    actualKMSpinPlusWallCoeff K (ell K j) =
      Polynomial.X + Polynomial.C (actualKMSpinPlusWallRead K (MvPolynomial.X j)) := by
  change actualKMSpinPlusWallCoeff K (MvPolynomial.X none + MvPolynomial.X (some j)) = _
  exact (map_add (actualKMSpinPlusWallCoeff K) _ _).trans
    (congrArg₂ (fun x y => x + y) (actualKMSpinPlusWallCoeff_X K none)
      (actualKMSpinPlusWallCoeff_X K (some j)))

theorem actualKMSpinPlusWallCoeff_last_two :
    actualKMSpinPlusWallCoeff K (ell K 3) * actualKMSpinPlusWallCoeff K (ell K 4) =
      Polynomial.X ^ 2 - Polynomial.C ((actualKMSpinPlusWallRead K (MvPolynomial.X (3 : Fin 5))) ^ 2) := by
  rw [actualKMSpinPlusWallCoeff_factor K 3, actualKMSpinPlusWallCoeff_factor K 4,
    actualKMSpinPlusWall_opposite, map_neg, map_pow]
  ring

#print axioms actualKMSpinPlusWallEquation_moment
#print axioms actualKMSpinPlusWall_opposite
#print axioms actualKMSpinPlusWallCoeff_X
#print axioms actualKMSpinPlusWallCoeff_factor
#print axioms actualKMSpinPlusWallCoeff_last_two
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
