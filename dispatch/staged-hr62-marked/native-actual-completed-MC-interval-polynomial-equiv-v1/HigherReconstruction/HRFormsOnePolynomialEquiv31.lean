import HigherReconstruction.HRFormsOnePolynomialLift31

/-! The two compositions on the original simplex relations and on
the two actual square-zero-extension coordinates. -/

noncomputable section
namespace HigherReconstruction.HRForms
open Polynomial
variable (k : Type) [Field k] [CharZero k]

local instance polynomialIntervalEquivAlgebra31 : Algebra k (PolynomialIntervalForms31 k) :=
  TrivSqZeroExt.algebra' k (Polynomial k) (Polynomial k) (Polynomial k)

omit [CharZero k] in
theorem formsOne_secondTime31 :
    x k (1 : Fin 2) false = 1 - x k (0 : Fin 2) false := by
  have h := sumT (k:=k) (n:=1)
  rw [Fin.sum_univ_two] at h
  apply eq_sub_of_add_eq
  exact (add_comm _ _).trans h

omit [CharZero k] in
theorem formsOne_secondDifferential31 :
    x k (1 : Fin 2) true = -x k (0 : Fin 2) true := by
  have h := sumD (k:=k) (n:=1)
  rw [Fin.sum_univ_two] at h
  let T := x k (0 : Fin 2) true
  let U := x k (1 : Fin 2) true
  change T + U = 0 at h
  change U = -T
  calc
    U = (-T + T) + U := by rw [neg_add_cancel, zero_add]
    _ = -T := by rw [add_assoc, h, add_zero]

theorem formsOnePolynomialLift_t31 :
    formsOnePolynomialLift31 k (polynomialIntervalT31 k) = x k (0 : Fin 2) false :=
  (formsOnePolynomialLift_inl31 k Polynomial.X).trans (formsOneEven_X31 k)

theorem formsOnePolynomialLift_dt31 :
    formsOnePolynomialLift31 k (polynomialIntervalDT31 k) = x k (0 : Fin 2) true := by
  change formsOnePolynomialLift31 k (TrivSqZeroExt.inr 1) = _
  rw [formsOnePolynomialLift_inr31, formsOneOdd_apply31, map_one, one_mul]

theorem formsOnePolynomial_liftRead31 :
    Function.LeftInverse (formsOnePolynomialLift31 k) (formsOnePolynomialRead31 k) := by
  have H : (formsOnePolynomialLift31 k).comp (formsOnePolynomialRead31 k) =
      AlgHom.id k (Forms k 1) := by
    apply alg_ext
    intro i b
    rw [AlgHom.comp_apply, formsOnePolynomialRead_generator31, AlgHom.id_apply]
    fin_cases i <;> cases b
    · exact formsOnePolynomialLift_t31 k
    · exact formsOnePolynomialLift_dt31 k
    · change formsOnePolynomialLift31 k (1 - polynomialIntervalT31 k) = _
      rw [map_sub, map_one, formsOnePolynomialLift_t31]
      exact (formsOne_secondTime31 k).symm
    · change formsOnePolynomialLift31 k (-polynomialIntervalDT31 k) = _
      rw [map_neg, formsOnePolynomialLift_dt31]
      exact (formsOne_secondDifferential31 k).symm
  intro a
  exact AlgHom.congr_fun H a

omit [CharZero k] in
theorem formsOnePolynomialRead_even31 :
    (formsOnePolynomialRead31 k).comp (formsOneEven31 k) =
      TrivSqZeroExt.inlAlgHom k (Polynomial k) (Polynomial k) := by
  apply Polynomial.algHom_ext
  change formsOnePolynomialRead31 k (formsOneEven31 k Polynomial.X) = TrivSqZeroExt.inl Polynomial.X
  rw [formsOneEven_X31, formsOnePolynomialRead_generator31]
  rfl

omit [CharZero k] in
theorem formsOnePolynomialRead_even_apply31 (p : Polynomial k) :
    formsOnePolynomialRead31 k (formsOneEven31 k p) = TrivSqZeroExt.inl p :=
  AlgHom.congr_fun (formsOnePolynomialRead_even31 k) p

omit [CharZero k] in
theorem formsOnePolynomialRead_odd31 (p : Polynomial k) :
    formsOnePolynomialRead31 k (formsOneOdd31 k p) = TrivSqZeroExt.inr p := by
  rw [formsOneOdd_apply31, map_mul, formsOnePolynomialRead_even_apply31,
    formsOnePolynomialRead_generator31]
  change TrivSqZeroExt.inl p * TrivSqZeroExt.inr (1 : Polynomial k) = TrivSqZeroExt.inr p
  rw [TrivSqZeroExt.inl_mul_inr]
  change TrivSqZeroExt.inr (p*1) = TrivSqZeroExt.inr p
  rw [mul_one]

theorem formsOnePolynomial_readLift31 :
    Function.RightInverse (formsOnePolynomialLift31 k) (formsOnePolynomialRead31 k) := by
  intro z
  rw [← z.inl_fst_add_inr_snd_eq]
  simp only [map_add, formsOnePolynomialLift_inl31, formsOnePolynomialLift_inr31,
    formsOnePolynomialRead_even_apply31, formsOnePolynomialRead_odd31]

def formsOnePolynomialEquiv31 : Forms k 1 ≃ₐ[k] PolynomialIntervalForms31 k :=
  AlgEquiv.ofBijective (formsOnePolynomialRead31 k)
    ⟨(formsOnePolynomial_liftRead31 k).injective, (formsOnePolynomial_readLift31 k).surjective⟩

#print axioms formsOnePolynomial_liftRead31
#print axioms formsOnePolynomial_readLift31
#print axioms formsOnePolynomialEquiv31
end HigherReconstruction.HRForms
end
