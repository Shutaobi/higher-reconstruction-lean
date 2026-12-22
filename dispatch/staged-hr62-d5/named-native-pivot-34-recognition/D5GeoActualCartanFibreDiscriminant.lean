import D5GeoActualCartanFibreAxisDerivatives
import D5GeoActualCartanFamilyCritical
import D5GeoActualCartanFamilyMirrorProduct
import Mathlib.Tactic.FinCases

/-! Set-theoretic Jacobian discriminant of the actual manuscript Cartan
family. Its geometric interpretation is a distinct application. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Weyl
universe u
variable {K : Type u} [Field K]

def ActualCartanFibreJacobianPoint (b : Vec K) (x y z : K) : Prop :=
  MvPolynomial.eval (actualCartanFibrePoint x y z) (ActualCartanFibrePolynomial b) = 0 ∧
    ∀ j : Fin 3, actualCartanFibreAxisDerivative b j x y z = 0

theorem actualCartanFibreJacobianPoint_iff_critical (b : Vec K) (x y z : K) :
    ActualCartanFibreJacobianPoint b x y z ↔ ActualFamilyCriticalPoint b x y z := by
  constructor
  · rintro ⟨he, hd⟩
    exact ⟨(actualCartanFibrePolynomial_eval b x y z).symm.trans he,
      (actualCartanFibreAxisDerivative_x b x y z).symm.trans (hd 0),
      (actualCartanFibreAxisDerivative_y b x y z).symm.trans (hd 1),
      (actualCartanFibreAxisDerivative_z b x y z).symm.trans (hd 2)⟩
  · rintro ⟨he, hx, hy, hz⟩
    refine ⟨(actualCartanFibrePolynomial_eval b x y z).trans he, ?_⟩
    intro k
    fin_cases k
    · exact (actualCartanFibreAxisDerivative_x b x y z).trans hx
    · exact (actualCartanFibreAxisDerivative_y b x y z).trans hy
    · exact (actualCartanFibreAxisDerivative_z b x y z).trans hz

theorem actualCartanFibreJacobian_exists_iff_critical (b : Vec K) :
    (∃ x y z, ActualCartanFibreJacobianPoint b x y z) ↔
      ∃ x y z, ActualFamilyCriticalPoint b x y z := by
  constructor
  · rintro ⟨x, y, z, h⟩
    exact ⟨x, y, z, (actualCartanFibreJacobianPoint_iff_critical b x y z).mp h⟩
  · rintro ⟨x, y, z, h⟩
    exact ⟨x, y, z, (actualCartanFibreJacobianPoint_iff_critical b x y z).mpr h⟩

variable [CharZero K]

theorem actualCartanFibreJacobian_exists_iff_doubleRoot_exact (b : Vec K) :
    (∃ x y z, ActualCartanFibreJacobianPoint b x y z) ↔
      ∃ y : K, (familyF b).eval y = 0 ∧ (familyF b).derivative.eval y = 0 ∧
        (y = 0 → ∃ z : K, z^2 = -((familyG b).derivative.eval 0)) :=
  (actualCartanFibreJacobian_exists_iff_critical b).trans
    (actualFamilyCriticalPoint_exists_iff_doubleRoot_exact b)

/-- The stated square root is automatic for the complex base in the
manuscript. No arbitrary-field rational-point assertion is made. -/
theorem actualCartanFibreJacobian_exists_iff_mirror (b : Vec K)
    (hsquare : ∃ z : K, z^2 = -((familyG b).derivative.eval 0)) :
    (∃ x y z, ActualCartanFibreJacobianPoint b x y z) ↔ Mirror b :=
  (actualCartanFibreJacobian_exists_iff_critical b).trans
    ((actualFamilyCriticalPoint_exists_iff_doubleRoot b hsquare).trans
      (actualFamilyF_common_root_iff_mirror b))

#print axioms actualCartanFibreJacobianPoint_iff_critical
#print axioms actualCartanFibreJacobian_exists_iff_critical
#print axioms actualCartanFibreJacobian_exists_iff_doubleRoot_exact
#print axioms actualCartanFibreJacobian_exists_iff_mirror
end HigherReconstruction.D5Contact.Formal.Geometry.Weyl
