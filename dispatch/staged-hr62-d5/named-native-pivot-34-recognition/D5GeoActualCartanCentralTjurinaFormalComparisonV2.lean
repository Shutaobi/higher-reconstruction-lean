import D5GeoActualCartanCentralTjurinaFormalRingComparison

/-! Scalar compatibility of the already separate formal-ring
comparison, using the literal two quotient algebra maps. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Weyl.CentralTjurina
universe u
variable (K : Type u) [Field K] [CharZero K]

def formalTjurinaAlgEquiv : FormalRing K ≃ₐ[K] Ring K where
  __ := formalTjurinaEquiv K
  commutes' r := by
    change formalTjurinaEquiv K (algebraMap K (FormalRing K) r) = algebraMap K (Ring K) r
    have hf : algebraMap K (FormalRing K) r =
        Ideal.Quotient.mk (formalJacobianIdeal K) (algebraMap K (Formal K) r) :=
      ((Ideal.Quotient.mkₐ K (formalJacobianIdeal K)).commutes r).symm
    have hp : algebraMap K (Ring K) r = mk K (MvPolynomial.C r) :=
      ((Ideal.Quotient.mkₐ K (jacobianIdeal K)).commutes r).symm
    have hc : polynomialInclusion K (MvPolynomial.C r) = algebraMap K (Formal K) r := by
      calc
        _ = MvPowerSeries.C r := MvPolynomial.coe_C r
        _ = _ := by rw [MvPowerSeries.c_eq_algebraMap]
    rw [hf, ← hc, hp]
    exact formalTjurinaEquiv_on_polynomial K (MvPolynomial.C r)

#print axioms formalTjurinaAlgEquiv
end HigherReconstruction.D5Contact.Formal.Geometry.Weyl.CentralTjurina
