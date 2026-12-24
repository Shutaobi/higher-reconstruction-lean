import HigherReconstruction.D5GeoMarked
import D5GeoKMUniversalSixthActualElimination

/-! At t=0 all five literal Cartan roots vanish, on the same
parameter map used by the original arc. Evaluation on the two
actual relative polynomial variables specializes coefficients by
the exact formal disk constant coefficient. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open GenericDoubleRoot Weyl Singular MvPolynomial
universe u
set_option autoImplicit false
variable (K : Type u) [Field K]

private theorem actualRootCoreConstantZero81 (c : K) (a b d e f : ℤ) :
    PowerSeries.constantCoeff (rootCore PowerSeries.C PowerSeries.X c a b d e f : Base K) = 0 := by
  simp [rootCore]

theorem originalActualParameterRootConstantZero81 (c : K) (j : Fin 5) :
    PowerSeries.constantCoeff (parameter c (MvPolynomial.X j)) = 0 := by
  rw [parameter_X]
  fin_cases j <;> exact actualRootCoreConstantZero81 K c _ _ _ _ _

def actualPolynomialTzeroRead81 (p q : K) : MvPolynomial Bool (Base K) →+* K :=
  MvPolynomial.eval₂Hom PowerSeries.constantCoeff (fun b => if b then q else p)

theorem actualPolynomialTzeroRead_C81 (p q : K) (a : Base K) :
    actualPolynomialTzeroRead81 K p q (MvPolynomial.C a) = PowerSeries.constantCoeff a :=
  MvPolynomial.eval₂Hom_C _ _ _

theorem actualPolynomialTzeroRead_first81 (p q : K) :
    actualPolynomialTzeroRead81 K p q (MvPolynomial.X false) = p :=
  MvPolynomial.eval₂Hom_X' _ _ _

theorem actualPolynomialTzeroRead_second81 (p q : K) :
    actualPolynomialTzeroRead81 K p q (MvPolynomial.X true) = q :=
  MvPolynomial.eval₂Hom_X' _ _ _

theorem actualOldUSigmaReadZeroFromOwnRoots81 (f : OldUBase K →+* K)
    (h : ∀ j : Fin 5, f (oldURoot K j) = 0) (n : ℕ) (hn : 0 < n) :
    f (oldUSigma K n) = 0 := by
  rw [oldUSigma,map_sum]
  apply Finset.sum_eq_zero
  intro J hJ
  have hc : J.card = n := (Finset.mem_powersetCard.mp hJ).2
  obtain ⟨k,hk⟩ := Finset.card_pos.mp (hc.symm ▸ hn)
  rw [map_prod]
  exact Finset.prod_eq_zero hk (h k)

#print axioms originalActualParameterRootConstantZero81
#print axioms actualPolynomialTzeroRead_C81
#print axioms actualPolynomialTzeroRead_first81
#print axioms actualPolynomialTzeroRead_second81
#print axioms actualOldUSigmaReadZeroFromOwnRoots81
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
