import D5ActualCartanUniversalCoordinateEval

/-! Read the coordinates from an actual map out of the fixed Cartan
quotient and recover that very map on the ambient polynomials. No
new point or different representative of the old source is chosen. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Weyl
universe u v
variable {K : Type u} [Field K] {A : Type v} [CommRing A]
variable (f : ActualCartanUniversalRing K →+* A)

def actualCartanUniversalPointGround : K →+* A :=
  f.comp (actualCartanUniversalScalar.comp MvPolynomial.C)

def actualCartanUniversalPointRoots : Vec A :=
  fun j => f (actualCartanUniversalScalar (actualCartanUniversalRoot K j))

def actualCartanUniversalPointFibre : Fin 3 → A :=
  fun j => f (Ideal.Quotient.mk (ActualCartanUniversalIdeal K) (MvPolynomial.X j))

theorem actualCartanUniversalPointCoordinateEval_matches :
    actualCartanUniversalCoordinateEval (actualCartanUniversalPointGround f)
      (actualCartanUniversalPointRoots f) (actualCartanUniversalPointFibre f) =
    f.comp (Ideal.Quotient.mk (ActualCartanUniversalIdeal K)) := by
  have h : MvPolynomial.eval₂Hom (actualCartanUniversalPointGround f) (actualCartanUniversalPointRoots f) =
      f.comp actualCartanUniversalScalar := by
    apply MvPolynomial.ringHom_ext
    · intro a
      exact MvPolynomial.eval₂Hom_C _ _ _
    · intro j
      exact MvPolynomial.eval₂Hom_X' _ _ _
  apply MvPolynomial.ringHom_ext
  · intro a
    change MvPolynomial.eval₂Hom
      (MvPolynomial.eval₂Hom (actualCartanUniversalPointGround f) (actualCartanUniversalPointRoots f))
      (actualCartanUniversalPointFibre f) (MvPolynomial.C a) =
        f (Ideal.Quotient.mk (ActualCartanUniversalIdeal K) (MvPolynomial.C a))
    rw [MvPolynomial.eval₂Hom_C, h]
    rfl
  · intro j
    exact MvPolynomial.eval₂Hom_X' _ _ _

theorem actualCartanUniversalPoint_coordinates_zero :
    MvPolynomial.eval (actualCartanUniversalPointFibre f)
      (ActualCartanPolynomialOver (actualCartanUniversalPointRoots f)) = 0 := by
  rw [← actualCartanUniversalCoordinateEval_equation (actualCartanUniversalPointGround f),
    actualCartanUniversalPointCoordinateEval_matches]
  change f (Ideal.Quotient.mk (ActualCartanUniversalIdeal K) (actualCartanUniversalEquation K)) = 0
  have h : Ideal.Quotient.mk (ActualCartanUniversalIdeal K) (actualCartanUniversalEquation K) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  rw [h, map_zero]

#print axioms actualCartanUniversalPointCoordinateEval_matches
#print axioms actualCartanUniversalPoint_coordinates_zero
end HigherReconstruction.D5Contact.Formal.Geometry.Weyl
end
