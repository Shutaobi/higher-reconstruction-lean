import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.CommRing

/-! The same polynomial variables after change of the coefficient
ring. All change of normalized frames will be separate from this map. -/
noncomputable section
namespace HigherReconstruction.D5Contact.HROriginalPolynomialCoefficientEquiv
universe u v
variable (J : Type v) {A B : Type u} [CommRing A] [CommRing B] (e : A ≃+* B)

def polynomialCoefficientEquiv : MvPolynomial J A ≃+* MvPolynomial J B where
  toFun := MvPolynomial.map e.toRingHom
  map_mul' := (MvPolynomial.map e.toRingHom : MvPolynomial J A →+* MvPolynomial J B).map_mul
  map_add' := (MvPolynomial.map e.toRingHom : MvPolynomial J A →+* MvPolynomial J B).map_add
  invFun := MvPolynomial.map e.symm.toRingHom
  left_inv := by
    have h : (MvPolynomial.map e.symm.toRingHom : MvPolynomial J B →+* MvPolynomial J A).comp
        (MvPolynomial.map e.toRingHom : MvPolynomial J A →+* MvPolynomial J B) = RingHom.id _ := by
      apply MvPolynomial.ringHom_ext <;> intro x <;> simp
    exact fun x => DFunLike.congr_fun h x
  right_inv := by
    have h : (MvPolynomial.map e.toRingHom : MvPolynomial J A →+* MvPolynomial J B).comp
        (MvPolynomial.map e.symm.toRingHom : MvPolynomial J B →+* MvPolynomial J A) = RingHom.id _ := by
      apply MvPolynomial.ringHom_ext <;> intro x <;> simp
    exact fun x => DFunLike.congr_fun h x

theorem polynomialCoefficientEquiv_C (a : A) :
    polynomialCoefficientEquiv J e (MvPolynomial.C a) = MvPolynomial.C (e a) :=
  MvPolynomial.map_C e.toRingHom a

theorem polynomialCoefficientEquiv_X (j : J) :
    polynomialCoefficientEquiv J e (MvPolynomial.X j) = MvPolynomial.X j :=
  MvPolynomial.map_X e.toRingHom j

theorem polynomialCoefficientEquiv_inv_C (b : B) :
    (polynomialCoefficientEquiv J e).symm (MvPolynomial.C b) = MvPolynomial.C (e.symm b) :=
  MvPolynomial.map_C e.symm.toRingHom b

theorem polynomialCoefficientEquiv_inv_X (j : J) :
    (polynomialCoefficientEquiv J e).symm (MvPolynomial.X j) = MvPolynomial.X j :=
  MvPolynomial.map_X e.symm.toRingHom j

#print axioms polynomialCoefficientEquiv
#print axioms polynomialCoefficientEquiv_C
#print axioms polynomialCoefficientEquiv_X
#print axioms polynomialCoefficientEquiv_inv_C
#print axioms polynomialCoefficientEquiv_inv_X
end HigherReconstruction.D5Contact.HROriginalPolynomialCoefficientEquiv
