import D5ActualPivotFibreNonzeroRead
import D5GeoKMUniversalResidualRatioValues

/-! The exact residual `Ẑ`-fibre equation in a literal two-variable
polynomial ring over any residue field. In particular no such chart
has a two-dimensional fibre merely because roots collide. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open scoped BigOperators
universe u
variable {F : Type u} [Field F]
variable (b : Fin 5 → F) (r : Fin 5) (Z : F)

def actualPivotFibreP : MvPolynomial Bool F := MvPolynomial.X false
def actualPivotFibreQ : MvPolynomial Bool F := MvPolynomial.X true

def actualPivotFibreV : MvPolynomial Bool F :=
  actualPivotFibreP * actualPivotFibreQ - MvPolynomial.C (b r)

def actualPivotFibreEquation : MvPolynomial Bool F :=
  actualPivotFibreQ * (∏ j : Fin 5,
    if r < j then actualPivotFibreV b r + MvPolynomial.C (b j) else 1) -
    ((actualPivotFibreV b r) ^ 2 + MvPolynomial.C Z)

def actualPivotFibreEval (p q : F) : MvPolynomial Bool F →+* F :=
  MvPolynomial.eval₂Hom (RingHom.id F) (fun j => if j then q else p)

private theorem actualPivotFibreEval_P (p q : F) :
    actualPivotFibreEval p q (actualPivotFibreP : MvPolynomial Bool F) = p :=
  MvPolynomial.eval₂Hom_X' _ _ _
private theorem actualPivotFibreEval_Q (p q : F) :
    actualPivotFibreEval p q (actualPivotFibreQ : MvPolynomial Bool F) = q :=
  MvPolynomial.eval₂Hom_X' _ _ _
private theorem actualPivotFibreEval_C (p q z : F) :
    actualPivotFibreEval p q (MvPolynomial.C z) = z := MvPolynomial.eval₂Hom_C _ _ _

theorem actualPivotFibreEval_equation (p q : F) :
    actualPivotFibreEval p q (actualPivotFibreEquation b r Z) =
      q * (∏ j : Fin 5, if r < j then (p * q - b r) + b j else 1) -
        ((p * q - b r) ^ 2 + Z) := by
  have hv : actualPivotFibreEval p q (actualPivotFibreV b r) = p * q - b r := by
    simp only [actualPivotFibreV, map_sub, map_mul, actualPivotFibreEval_P,
      actualPivotFibreEval_Q, actualPivotFibreEval_C]
  have hp : actualPivotFibreEval p q (∏ j : Fin 5,
      if r < j then actualPivotFibreV b r + MvPolynomial.C (b j) else 1) =
      ∏ j : Fin 5, if r < j then (p * q - b r) + b j else 1 := by
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro j hj
    by_cases h : r < j
    · simp only [if_pos h, map_add, hv, actualPivotFibreEval_C]
    · rw [if_neg h, if_neg h, map_one]
  simp only [actualPivotFibreEquation, map_sub, map_mul, map_add, map_pow, actualPivotFibreEval_Q,
    actualPivotFibreEval_C, hp, hv]

variable [CharZero F]
theorem actualPivotFibreEquation_ne_zero : actualPivotFibreEquation b r Z ≠ 0 := by
  obtain ⟨p, q, h⟩ := actualPivotFibre_nonzero_read (b r) Z
    (fun x => ∏ j : Fin 5, if r < j then (x - b r) + b j else 1)
    (fun p q => actualPivotFibreEval p q (actualPivotFibreEquation b r Z))
    (fun p q => actualPivotFibreEval_equation b r Z p q)
  intro e
  exact h (by rw [e, map_zero])

#print axioms actualPivotFibreEval_equation
#print axioms actualPivotFibreEquation_ne_zero
end HigherReconstruction.D5ActualAffine
end
