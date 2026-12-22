import D5ActualAffineCBHRepDeltaGaugeConj
import D5ActualAffineCBHRepDeltaCanonicalMatrix

/-! The same block gauge group over any commutative base, represented
using its matrix and inverse entries. Variables occur only in the
actual six diagonal blocks, and both inverse identities are imposed. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation.UniversalDelta
open DeltaMatrices (Mat)

universe u

def GaugeCoordinateSlot := {ij : Fin 8 × Fin 8 // rowVertex ij.1 = rowVertex ij.2}
abbrev GaugeCoordinateLetter := Bool × GaugeCoordinateSlot

variable (R : Type u) [CommRing R]

abbrev GaugePolynomial := MvPolynomial GaugeCoordinateLetter R

def gaugeRawMatrix (b : Bool) : Mat (GaugePolynomial R) :=
  Matrix.of fun i j =>
    if h : rowVertex i = rowVertex j then MvPolynomial.X (b, ⟨(i, j), h⟩) else 0

theorem gaugeRawMatrix_same (b : Bool) (i j : Fin 8) (h : rowVertex i = rowVertex j) :
    gaugeRawMatrix R b i j = MvPolynomial.X (b, ⟨(i, j), h⟩) := by
  simp [gaugeRawMatrix, h]

theorem gaugeRawMatrix_different (b : Bool) (i j : Fin 8) (h : rowVertex i ≠ rowVertex j) :
    gaugeRawMatrix R b i j = 0 := by
  simp [gaugeRawMatrix, h]

def gaugeRawInverseEquation (b : Bool) : Mat (GaugePolynomial R) :=
  gaugeRawMatrix R b * gaugeRawMatrix R (!b) - 1

def gaugeEquationEntry (s : Bool × Fin 8 × Fin 8) : GaugePolynomial R :=
  gaugeRawInverseEquation R s.1 s.2.1 s.2.2

def gaugeCoordinateIdeal : Ideal (GaugePolynomial R) :=
  Ideal.span (Set.range (gaugeEquationEntry R))

abbrev GaugeCoordinate := GaugePolynomial R ⧸ (gaugeCoordinateIdeal R)

def gaugeCoordinateMk : GaugePolynomial R →ₐ[R] GaugeCoordinate R :=
  Ideal.Quotient.mkₐ R (gaugeCoordinateIdeal R)

def gaugeCoordinateMatrix (b : Bool) : Mat (GaugeCoordinate R) :=
  (gaugeCoordinateMk R).toRingHom.mapMatrix (gaugeRawMatrix R b)

theorem gaugeCoordinateMatrix_inverse (b : Bool) :
    gaugeCoordinateMatrix R b * gaugeCoordinateMatrix R (!b) = 1 := by
  have h : (gaugeCoordinateMk R).toRingHom.mapMatrix (gaugeRawInverseEquation R b) = 0 := by
    apply Matrix.ext
    intro i j
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨(b, i, j), rfl⟩)
  rw [gaugeRawInverseEquation, map_sub, map_mul, map_one] at h
  exact sub_eq_zero.mp h

def gaugeCoordinateUniversal : BlockGauge (GaugeCoordinate R) :=
  ⟨⟨gaugeCoordinateMatrix R false, gaugeCoordinateMatrix R true,
    gaugeCoordinateMatrix_inverse R false, gaugeCoordinateMatrix_inverse R true⟩,
    (preserves_projectors_iff_offBlock _).mpr (by
      intro i j h
      change gaugeCoordinateMk R (gaugeRawMatrix R false i j) = 0
      rw [gaugeRawMatrix_different R false i j h, map_zero])⟩

theorem gaugeCoordinateUniversal_val :
    ((gaugeCoordinateUniversal R).val : Mat (GaugeCoordinate R)) = gaugeCoordinateMatrix R false :=
  rfl

theorem gaugeCoordinateUniversal_inv :
    (((gaugeCoordinateUniversal R).val⁻¹ : (Mat (GaugeCoordinate R))ˣ) : Mat (GaugeCoordinate R)) =
      gaugeCoordinateMatrix R true :=
  rfl

#print axioms gaugeCoordinateMatrix_inverse
#print axioms gaugeCoordinateUniversal_val
#print axioms gaugeCoordinateUniversal_inv
end UniversalDelta
