import HigherReconstruction.DiagonalBRTVBoundedQuotientDOne

/-! Exact transport and parity coefficients used in the length-one square.
No positive-length square is asserted here. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient

open BoundedCoh
universe u
variable {R : Type u} [CommRing R] {A B : BoundedCoh R}

theorem regrade_refl_word {p : ℤ} (f : Homogeneous A B p) :
    regrade rfl f = f := by
  funext i
  apply LinearMap.ext
  intro x
  rfl

theorem delta_regrade_word {p q : ℤ} (h : p = q) (f : Homogeneous A B p) :
    delta q (regrade h f) =
      regrade (congrArg (fun z : ℤ => z+1) h) (delta p f) := by
  subst q
  simp only [regrade_refl_word]

theorem regrade_smul_word {p q : ℤ} (h : p = q) (c : R) (f : Homogeneous A B p) :
    regrade h (c • f) = c • regrade h f := by
  subst q
  simp only [regrade_refl_word]

variable (k : Type u) [Field k] [Algebra k R]

theorem algebraMap_degreeSign_word (q : ℤ) :
    algebraMap k R (degreeSign k q) = degreeSign R q := by
  by_cases h : q % 2 = 0 <;> simp [degreeSign, h]

theorem degreeSign_pred_word (q : ℤ) :
    degreeSign R (q-1) = -degreeSign R q := by
  have e := degreeSign_succ (R:=R) (q-1)
  rw [show (q-1)+1 = q by omega] at e
  rw [e, neg_neg]

/-- The actual mixed coefficients in δM + M D_int. The first multiplies
δg∘f; the second multiplies g∘δf. The internal cross sign is first
degreeSign(r) plus its predecessor, the same cancellation as the
second coefficient before multiplication. -/
theorem merge_square_signs_word (r : ℤ) :
    (degreeSign R r + degreeSign R (r+1) = 0) ∧
    (degreeSign R r + degreeSign R (r-1) = 0) ∧
    (degreeSign R r * degreeSign R r + degreeSign R (r-1) * degreeSign R r = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [degreeSign_succ, add_neg_cancel]
  · rw [degreeSign_pred_word, add_neg_cancel]
  · rw [← add_mul, degreeSign_pred_word, add_neg_cancel, zero_mul]

#print axioms regrade_refl_word
#print axioms delta_regrade_word
#print axioms regrade_smul_word
#print axioms algebraMap_degreeSign_word
#print axioms degreeSign_pred_word
#print axioms merge_square_signs_word

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
