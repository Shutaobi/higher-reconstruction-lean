import D5ActualAffineCBHRepDeltaCanonicalMatrix
import Mathlib.Algebra.MvPolynomial.Eval

/-! A test of the fixed-projector representation functor is a
commutative algebra of the actual base, with ten arrow matrices,
genuine δ block support, and the six literal matrix moments. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation.UniversalDelta
open DeltaMatrices (Mat E)
universe u v
variable {R : Type u} [CommRing R]

structure TestPoint (lam : Option V → R) (S : Type v) [CommRing S] [Algebra R S] where
  arrow : Arrow → Mat S
  block : ∀ a, Block a.sourceVertex a.targetVertex (arrow a)
  moment : ∀ v, momentForm arrow v = algebraMap R S (lam v) • E S v

variable {lam : Option V → R} {S : Type v} [CommRing S] [Algebra R S] (x : TestPoint lam S)

def polynomialPointRead : Polynomial R →ₐ[R] S :=
  MvPolynomial.aeval (fun s : Slot => x.arrow s.val.1 s.val.2.1 s.val.2.2)

theorem polynomialPointRead_X (s : Slot) :
    polynomialPointRead x (MvPolynomial.X s) = x.arrow s.val.1 s.val.2.1 s.val.2.2 :=
  MvPolynomial.aeval_X _ _

theorem polynomialPointRead_arrow (a : Arrow) :
    (polynomialPointRead x).toRingHom.mapMatrix (rawArrow R a) = x.arrow a := by
  apply Matrix.ext
  intro i j
  change polynomialPointRead x (rawArrow R a i j) = x.arrow a i j
  by_cases h : SlotCondition a i j
  · rw [rawArrow_entry_of_valid R a i j h]
    exact polynomialPointRead_X x ⟨(a, i, j), h⟩
  · rw [rawArrow_entry_of_invalid R a i j h, map_zero]
    by_cases hi : rowVertex i = a.sourceVertex
    · exact (block_entry_zero_right (x.block a) i j (fun hj => h ⟨hi, hj⟩)).symm
    · exact (block_entry_zero_left (x.block a) i j hi).symm

theorem polynomialPointRead_moment (v : Option V) :
    (polynomialPointRead x).toRingHom.mapMatrix (rawMoment lam v) = 0 := by
  rw [rawMoment, map_sub, map_momentForm, map_matrix_smul, map_E]
  have hc : (polynomialPointRead x).toRingHom (MvPolynomial.C (lam v)) = algebraMap R S (lam v) :=
    (polynomialPointRead x).commutes (lam v)
  simp only [polynomialPointRead_arrow, hc, x.moment, sub_self]

#print axioms polynomialPointRead_X
#print axioms polynomialPointRead_arrow
#print axioms polynomialPointRead_moment
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation.UniversalDelta
