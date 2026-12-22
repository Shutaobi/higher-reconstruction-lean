import D5ActualAffineCBHRepDeltaTestPoint

/-! The literal coordinate quotient represents all fixed-projector
δ test matrices over arbitrary commutative algebras over the same
base. Both extension and exact uniqueness read the real slot variables. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation.UniversalDelta
open DeltaMatrices (Mat)
universe u v
variable {R : Type u} [CommRing R] {lam : Option V → R}
variable {S : Type v} [CommRing S] [Algebra R S] (x : TestPoint lam S)

theorem polynomialPointRead_momentIdeal :
    momentIdeal lam ≤ RingHom.ker (polynomialPointRead x).toRingHom := by
  apply Ideal.span_le.mpr
  intro p hp
  rcases hp with ⟨s, rfl⟩
  apply RingHom.mem_ker.mpr
  exact congrArg (fun M : Mat S => M s.val.1 s.val.2) (polynomialPointRead_moment x (rowVertex s.val.1))

theorem polynomialPointRead_kills (p : Polynomial R) (h : p ∈ momentIdeal lam) :
    polynomialPointRead x p = 0 :=
  RingHom.mem_ker.mp (polynomialPointRead_momentIdeal x h)

def pointRead : CoordinateRing lam →ₐ[R] S :=
  Ideal.Quotient.liftₐ (momentIdeal lam) (polynomialPointRead x) (polynomialPointRead_kills x)

theorem pointRead_quotientRead (p : Polynomial R) :
    pointRead x (quotientRead lam p) = polynomialPointRead x p :=
  AlgHom.congr_fun
    (Ideal.Quotient.liftₐ_comp (momentIdeal lam) (polynomialPointRead x) (polynomialPointRead_kills x)) p

theorem pointRead_arrow (a : Arrow) :
    (pointRead x).toRingHom.mapMatrix (coordinateArrow lam a) = x.arrow a := by
  apply Matrix.ext
  intro i j
  change pointRead x (quotientRead lam (rawArrow R a i j)) = x.arrow a i j
  rw [pointRead_quotientRead]
  exact congrArg (fun M : Mat S => M i j) (polynomialPointRead_arrow x a)

theorem pointRead_unique (f : CoordinateRing lam →ₐ[R] S)
    (h : ∀ a, f.toRingHom.mapMatrix (coordinateArrow lam a) = x.arrow a) : f = pointRead x := by
  apply Ideal.Quotient.algHom_ext R
  apply MvPolynomial.algHom_ext
  rintro ⟨⟨a, i, j⟩, hs⟩
  have ha := congrArg (fun M : Mat S => M i j) (h a)
  change f (coordinateArrow lam a i j) = x.arrow a i j at ha
  rw [coordinateArrow_valid lam a i j hs] at ha
  change f (quotientRead lam (MvPolynomial.X ⟨(a, i, j), hs⟩)) =
    pointRead x (quotientRead lam (MvPolynomial.X ⟨(a, i, j), hs⟩))
  exact ha.trans ((pointRead_quotientRead x _).trans (polynomialPointRead_X x ⟨(a, i, j), hs⟩)).symm

theorem coordinateRepresents : ∃! f : CoordinateRing lam →ₐ[R] S,
    ∀ a, f.toRingHom.mapMatrix (coordinateArrow lam a) = x.arrow a :=
  ⟨pointRead x, pointRead_arrow x, fun f hf => pointRead_unique x f hf⟩

#print axioms polynomialPointRead_momentIdeal
#print axioms pointRead_arrow
#print axioms coordinateRepresents
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation.UniversalDelta
