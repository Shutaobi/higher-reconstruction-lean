import D5ActualAffineCBHRepDeltaMoment
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Coordinate quotient for the genuine fixed-projector δ
representation functor. The generators are precisely the entries
inside the six vertex blocks, not a quotient of a surface model. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation.UniversalDelta

universe u
variable {R : Type u} [CommRing R]

def EquationSlot := {p : Fin 8 × Fin 8 // rowVertex p.1 = rowVertex p.2}

def momentPolynomial (lam : Option V → R) (s : EquationSlot) : Polynomial R :=
  rawMoment lam (rowVertex s.val.1) s.val.1 s.val.2

def momentIdeal (lam : Option V → R) : Ideal (Polynomial R) :=
  Ideal.span (Set.range (momentPolynomial lam))

abbrev CoordinateRing (lam : Option V → R) := Polynomial R ⧸ momentIdeal lam

def quotientRead (lam : Option V → R) : Polynomial R →ₐ[R] CoordinateRing lam :=
  Ideal.Quotient.mkₐ R (momentIdeal lam)

theorem quotientRead_momentPolynomial (lam : Option V → R) (s : EquationSlot) :
    quotientRead lam (momentPolynomial lam s) = 0 := by
  change Ideal.Quotient.mk (momentIdeal lam) (momentPolynomial lam s) = 0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨s, rfl⟩)

theorem quotientRead_moment_entry (lam : Option V → R) (v : Option V) (i j : Fin 8) :
    quotientRead lam (rawMoment lam v i j) = 0 := by
  by_cases hi : rowVertex i = v
  · by_cases hj : rowVertex j = v
    · let s : EquationSlot := ⟨(i, j), hi.trans hj.symm⟩
      have h := quotientRead_momentPolynomial lam s
      change quotientRead lam (rawMoment lam (rowVertex i) i j) = 0 at h
      simpa only [hi] using h
    · rw [block_entry_zero_right (rawMoment_block lam v) i j hj, map_zero]
  · rw [block_entry_zero_left (rawMoment_block lam v) i j hi, map_zero]

#print axioms quotientRead_momentPolynomial
#print axioms quotientRead_moment_entry
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation.UniversalDelta
