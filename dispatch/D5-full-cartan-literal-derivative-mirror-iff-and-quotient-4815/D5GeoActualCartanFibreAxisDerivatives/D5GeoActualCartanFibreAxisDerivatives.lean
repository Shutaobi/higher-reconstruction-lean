import D5GeoActualCartanFibrePolynomial
import Mathlib.Algebra.Polynomial.Derivative

/-! Actual coordinate-line derivatives at the same point of the same
three-variable Cartan polynomial, including at Y=0. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Weyl
universe u
variable {K : Type u} [Field K]

def actualCartanFibreAxis (j : Fin 3) (x y z : K) (i : Fin 3) : Polynomial K :=
  Polynomial.C (actualCartanFibrePoint x y z i) + if i = j then Polynomial.X else 0

def actualCartanFibreAxisRead (b : Vec K) (j : Fin 3) (x y z : K) : Polynomial K :=
  MvPolynomial.eval₂Hom Polynomial.C (actualCartanFibreAxis j x y z)
    (ActualCartanFibrePolynomial b)

def actualCartanFibreAxisDerivative (b : Vec K) (j : Fin 3) (x y z : K) : K :=
  (actualCartanFibreAxisRead b j x y z).derivative.eval 0

private theorem cartanAxis_self (j : Fin 3) (x y z : K) :
    actualCartanFibreAxis j x y z j = Polynomial.C (actualCartanFibrePoint x y z j) + Polynomial.X := by
  rw [actualCartanFibreAxis, if_pos rfl]

private theorem cartanAxis_other {i j : Fin 3} (h : i ≠ j) (x y z : K) :
    actualCartanFibreAxis j x y z i = Polynomial.C (actualCartanFibrePoint x y z i) := by
  rw [actualCartanFibreAxis, if_neg h, add_zero]

private theorem cartanAxis_poly_eval_zero (p : Polynomial K) (a : K) :
    (p.eval₂ Polynomial.C (Polynomial.C a + Polynomial.X)).eval 0 = p.eval a := by
  change (p.comp (Polynomial.C a + Polynomial.X)).eval 0 = p.eval a
  rw [Polynomial.eval_comp]
  simp

theorem actualCartanFibreAxisDerivative_x (b : Vec K) (x y z : K) :
    actualCartanFibreAxisDerivative b 0 x y z = 2 * x := by
  unfold actualCartanFibreAxisDerivative actualCartanFibreAxisRead
  rw [actualCartanFibrePolynomial_read, cartanAxis_self,
    cartanAxis_other (show (1 : Fin 3) ≠ 0 by decide),
    cartanAxis_other (show (2 : Fin 3) ≠ 0 by decide),
    actualCartanFibrePoint_x, actualCartanFibrePoint_y, actualCartanFibrePoint_z,
    Polynomial.eval₂_at_apply]
  simp [Polynomial.derivative_sq, Polynomial.derivative_mul, Polynomial.eval_mul]

theorem actualCartanFibreAxisDerivative_y (b : Vec K) (x y z : K) :
    actualCartanFibreAxisDerivative b 1 x y z = z^2 + (familyG b).derivative.eval y := by
  unfold actualCartanFibreAxisDerivative actualCartanFibreAxisRead
  rw [actualCartanFibrePolynomial_read, cartanAxis_self,
    cartanAxis_other (show (0 : Fin 3) ≠ 1 by decide),
    cartanAxis_other (show (2 : Fin 3) ≠ 1 by decide),
    actualCartanFibrePoint_x, actualCartanFibrePoint_y, actualCartanFibrePoint_z,
    Polynomial.derivative_add, Polynomial.derivative_eval₂_C]
  simp [Polynomial.derivative_sq, Polynomial.derivative_mul, Polynomial.eval_mul,
    cartanAxis_poly_eval_zero]

theorem actualCartanFibreAxisDerivative_z (b : Vec K) (x y z : K) :
    actualCartanFibreAxisDerivative b 2 x y z = 2 * (y * z + orbitProduct b) := by
  unfold actualCartanFibreAxisDerivative actualCartanFibreAxisRead
  rw [actualCartanFibrePolynomial_read, cartanAxis_self,
    cartanAxis_other (show (0 : Fin 3) ≠ 2 by decide),
    cartanAxis_other (show (1 : Fin 3) ≠ 2 by decide),
    actualCartanFibrePoint_x, actualCartanFibrePoint_y, actualCartanFibrePoint_z,
    Polynomial.eval₂_at_apply]
  calc
    _ = y * (2 * z) + 2 * orbitProduct b := by
      simp [Polynomial.derivative_sq, Polynomial.derivative_mul, Polynomial.eval_mul]
    _ = _ := by ring

#print axioms actualCartanFibreAxisDerivative_x
#print axioms actualCartanFibreAxisDerivative_y
#print axioms actualCartanFibreAxisDerivative_z
end HigherReconstruction.D5Contact.Formal.Geometry.Weyl
