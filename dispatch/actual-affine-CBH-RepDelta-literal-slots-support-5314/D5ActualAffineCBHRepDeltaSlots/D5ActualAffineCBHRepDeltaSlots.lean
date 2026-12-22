import D5ActualAffineCBHDeltaMatrixProjectors
import Mathlib.Algebra.MvPolynomial.Basic

/-! Actual δ-indexing of the doubled affine D₅ diagram. A polynomial
coordinate is present only for a slot of its source/target blocks;
all other entries of the universal arrow matrix are literally zero. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation.UniversalDelta
open DeltaMatrices (Mat)
open Edge

inductive Arrow
  | finite (a : Edge)
  | out
  | back

def Arrow.sourceVertex : Arrow → Option V
  | .finite a => some (src a)
  | .out => none
  | .back => some 1

def Arrow.targetVertex : Arrow → Option V
  | .finite a => some (src (rev a))
  | .out => some 1
  | .back => none

def rowVertex (i : Fin 8) : Option V :=
  ![none, some 0, some 1, some 1, some 2, some 2, some 3, some 4] i

def SlotCondition (a : Arrow) (i j : Fin 8) : Prop :=
  rowVertex i = a.sourceVertex ∧ rowVertex j = a.targetVertex

instance (a : Arrow) (i j : Fin 8) : Decidable (SlotCondition a i j) :=
  inferInstanceAs (Decidable (rowVertex i = a.sourceVertex ∧ rowVertex j = a.targetVertex))

def Slot := {s : Arrow × Fin 8 × Fin 8 // SlotCondition s.1 s.2.1 s.2.2}

universe u
variable (R : Type u) [CommRing R]

abbrev Polynomial := MvPolynomial Slot R

def rawArrow (a : Arrow) : Mat (Polynomial R) :=
  Matrix.of fun i j => if h : SlotCondition a i j then MvPolynomial.X ⟨(a, i, j), h⟩ else 0

theorem rawArrow_entry_of_valid (a : Arrow) (i j : Fin 8) (h : SlotCondition a i j) :
    rawArrow R a i j = MvPolynomial.X ⟨(a, i, j), h⟩ := by
  simp [rawArrow, h]

theorem rawArrow_entry_of_invalid (a : Arrow) (i j : Fin 8) (h : ¬SlotCondition a i j) :
    rawArrow R a i j = 0 := by
  simp [rawArrow, h]

#print axioms rawArrow_entry_of_valid
#print axioms rawArrow_entry_of_invalid
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation.UniversalDelta
