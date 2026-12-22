import D5GeoActualCBHTraceCoefficientTransport

/-! Read the trace-zero scalar numerator in the exact original
coefficient ring. No division by the surface coordinate is needed:
the original literal familyG is exactly the polynomial factor. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5Contact.Formal.Geometry.Weyl
open scoped BigOperators
universe u
variable (K : Type u) [Field K] [CharZero K]
local notation "B" => ActualCBHAffineTraceBase K
local notation "S" => Polynomial B
local notation "b" => originalCBHTraceCartanRead K

def originalTraceBoddingtonZeroQ : S :=
  ∏ j : Fin 5, (Polynomial.X - Polynomial.C (b j))

theorem originalTraceBoddingtonZeroQ_product :
    originalTraceBoddingtonZeroQ K *
      (originalTraceBoddingtonZeroQ K).comp (-Polynomial.X) =
        -((familyF b).comp (Polynomial.X ^ 2)) := by
  simp only [originalTraceBoddingtonZeroQ, familyF, Fin.prod_univ_five,
    Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, map_pow]
  ring

theorem originalTraceBoddingtonZeroQ_eval :
    (originalTraceBoddingtonZeroQ K).eval 0 = -(orbitProduct b) := by
  simp only [originalTraceBoddingtonZeroQ, Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, orbitProduct, Fin.prod_univ_five]
  ring

theorem originalTraceBoddingtonZeroNumerator :
    -(4 : S) * originalTraceBoddingtonZeroQ K *
        (originalTraceBoddingtonZeroQ K).comp (-Polynomial.X) +
        Polynomial.C (2 * (originalTraceBoddingtonZeroQ K).eval 0) ^ 2 =
      ((2 : S) * Polynomial.X) ^ 2 * (familyG b).comp (Polynomial.X ^ 2) := by
  let y : S := Polynomial.X ^ 2
  have h := congrArg (fun p : S => p.comp y) (family_relation b)
  rw [Polynomial.mul_comp, Polynomial.X_comp, Polynomial.sub_comp, Polynomial.C_comp,
    family_zero, map_neg, map_pow, sub_neg_eq_add] at h
  rw [mul_assoc, originalTraceBoddingtonZeroQ_product, originalTraceBoddingtonZeroQ_eval,
    map_mul, map_ofNat, map_neg]
  change -(4 : S) * -((familyF b).comp y) + (2 * -Polynomial.C (orbitProduct b)) ^ 2 =
    ((2 : S) * Polynomial.X) ^ 2 * (familyG b).comp y
  calc
    _ = 4 * ((familyF b).comp y + Polynomial.C (orbitProduct b) ^ 2) := by ring
    _ = 4 * (y * (familyG b).comp y) := by rw [h]
    _ = _ := by simp only [y]; ring

#print axioms originalTraceBoddingtonZeroQ_product
#print axioms originalTraceBoddingtonZeroQ_eval
#print axioms originalTraceBoddingtonZeroNumerator
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
