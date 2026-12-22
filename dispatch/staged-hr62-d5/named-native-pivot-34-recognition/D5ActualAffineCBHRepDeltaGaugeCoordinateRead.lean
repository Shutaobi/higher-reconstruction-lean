import D5ActualAffineCBHRepDeltaGaugeCoordinate
import D5ActualAffineCBHRepDeltaGaugeInverse

/-! The universal matrix and inverse specialize uniquely to the actual
old block gauge on every commutative test algebra, with no radical. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation.UniversalDelta
open DeltaMatrices (Mat)

universe u v
variable {S : Type v} [CommRing S] (g : BlockGauge S)

def gaugeTestMatrix : Bool → Mat S
  | false => (g.val : Mat S)
  | true => ((g.val⁻¹ : (Mat S)ˣ) : Mat S)

theorem gaugeTestMatrix_inverse (b : Bool) :
    gaugeTestMatrix g b * gaugeTestMatrix g (!b) = 1 := by
  cases b
  · exact g.val.val_inv
  · exact g.val.inv_val

theorem gaugeTestMatrix_different (b : Bool) (i j : Fin 8) (h : rowVertex i ≠ rowVertex j) :
    gaugeTestMatrix g b i j = 0 := by
  cases b
  · exact (preserves_projectors_iff_offBlock _).mp g.property i j h
  · exact blockGaugeInv_offBlock g i j h

variable {R : Type u} [CommRing R] [Algebra R S]

def gaugePolynomialRead : GaugePolynomial R →ₐ[R] S :=
  MvPolynomial.aeval (fun s => gaugeTestMatrix g s.1 s.2.val.1 s.2.val.2)

theorem gaugePolynomialRead_matrix (b : Bool) :
    (gaugePolynomialRead (R := R) g).toRingHom.mapMatrix (gaugeRawMatrix R b) = gaugeTestMatrix g b := by
  apply Matrix.ext
  intro i j
  change gaugePolynomialRead (R := R) g (gaugeRawMatrix R b i j) = gaugeTestMatrix g b i j
  by_cases h : rowVertex i = rowVertex j
  · rw [gaugeRawMatrix_same R b i j h]
    exact MvPolynomial.aeval_X _ _
  · rw [gaugeRawMatrix_different R b i j h, map_zero]
    exact (gaugeTestMatrix_different g b i j h).symm

theorem gaugePolynomialRead_kills :
    gaugeCoordinateIdeal R ≤ RingHom.ker (gaugePolynomialRead (R := R) g).toRingHom := by
  apply Ideal.span_le.mpr
  rintro _ ⟨⟨b, i, j⟩, rfl⟩
  apply RingHom.mem_ker.mpr
  have h : (gaugePolynomialRead (R := R) g).toRingHom.mapMatrix (gaugeRawInverseEquation R b) = 0 := by
    rw [gaugeRawInverseEquation, map_sub, map_mul, map_one, gaugePolynomialRead_matrix,
      gaugePolynomialRead_matrix, gaugeTestMatrix_inverse, sub_self]
  exact congrArg (fun M : Mat S => M i j) h

private theorem gaugePolynomialRead_zero (p : GaugePolynomial R) (hp : p ∈ gaugeCoordinateIdeal R) :
    gaugePolynomialRead (R := R) g p = 0 :=
  RingHom.mem_ker.mp (gaugePolynomialRead_kills g hp)

def gaugeCoordinateRead : GaugeCoordinate R →ₐ[R] S :=
  Ideal.Quotient.liftₐ (gaugeCoordinateIdeal R)
    (gaugePolynomialRead (R := R) g) (gaugePolynomialRead_zero g)

theorem gaugeCoordinateRead_mk (p : GaugePolynomial R) :
    gaugeCoordinateRead (R := R) g (gaugeCoordinateMk R p) =
      gaugePolynomialRead (R := R) g p :=
  AlgHom.congr_fun
    (Ideal.Quotient.liftₐ_comp (gaugeCoordinateIdeal R) (gaugePolynomialRead (R := R) g)
      (gaugePolynomialRead_zero g)) p

theorem gaugeCoordinateRead_matrix (b : Bool) :
    (gaugeCoordinateRead (R := R) g).toRingHom.mapMatrix (gaugeCoordinateMatrix R b) =
      gaugeTestMatrix g b := by
  apply Matrix.ext
  intro i j
  calc
    _ = gaugePolynomialRead (R := R) g (gaugeRawMatrix R b i j) := gaugeCoordinateRead_mk g _
    _ = _ := congrArg (fun M : Mat S => M i j) (gaugePolynomialRead_matrix g b)

theorem gaugeCoordinateRead_unique (f : GaugeCoordinate R →ₐ[R] S)
    (h : ∀ b, f.toRingHom.mapMatrix (gaugeCoordinateMatrix R b) = gaugeTestMatrix g b) :
    f = gaugeCoordinateRead (R := R) g := by
  apply Ideal.Quotient.algHom_ext R
  apply MvPolynomial.algHom_ext
  rintro ⟨b, ⟨⟨i, j⟩, hij⟩⟩
  have hm := congrArg (fun M : Mat S => M i j) ((h b).trans (gaugeCoordinateRead_matrix g b).symm)
  change f (gaugeCoordinateMk R (gaugeRawMatrix R b i j)) =
    gaugeCoordinateRead (R := R) g (gaugeCoordinateMk R (gaugeRawMatrix R b i j)) at hm
  simpa only [gaugeRawMatrix_same R b i j hij] using hm

theorem gaugeCoordinateRepresents :
    ∃! f : GaugeCoordinate R →ₐ[R] S,
      ∀ b, f.toRingHom.mapMatrix (gaugeCoordinateMatrix R b) = gaugeTestMatrix g b :=
  ⟨gaugeCoordinateRead (R := R) g, gaugeCoordinateRead_matrix g,
    fun f hf => gaugeCoordinateRead_unique g f hf⟩

#print axioms gaugeCoordinateRead_matrix
#print axioms gaugeCoordinateRepresents
end UniversalDelta
