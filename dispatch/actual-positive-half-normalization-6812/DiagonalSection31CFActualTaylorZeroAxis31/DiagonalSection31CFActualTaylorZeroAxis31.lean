import HigherReconstruction.DiagonalSection31CFActualTrackedAxisPolynomial31
import HigherReconstruction.HHAngularAxisLaurent

/-! Freezing one original period slot to zero is substitution in the
same polynomial. The polynomial identity on this coordinate hyperplane
uses the same `nat_grid`, not a new analytic parameter. -/

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
variable {k : Type} [Field k] [CharZero k]

theorem printedCFEvalZeroAxis31 {n : ℕ} (F : MvPolynomial (Fin n) k) (i : Fin n)
    (h : ∀ e : Fin n → ℤ, e i = 0 → MvPolynomial.eval (fun p => (e p:k)) F = 0)
    (u : Fin n → k) (hu : u i = 0) : MvPolynomial.eval u F = 0 := by
  let S : Fin n → MvPolynomial (Fin n) k := fun p => if p = i then 0 else MvPolynomial.X p
  have hEval (v : Fin n → k) :
      MvPolynomial.eval v (MvPolynomial.aeval S F) =
        MvPolynomial.eval (fun p => if p = i then 0 else v p) F := by
    rw [printedCFCutEvalSubst31]
    have hv : (fun p => MvPolynomial.eval v (S p)) = (fun p => if p = i then 0 else v p) := by
      funext p
      by_cases hp : p = i <;> simp [S,hp]
    rw [hv]
  have hzero : MvPolynomial.aeval S F = 0 := by
    apply nat_grid
    intro q
    change MvPolynomial.eval (fun p => ((q p:ℤ):k)) (MvPolynomial.aeval S F) = 0
    rw [hEval]
    let e : Fin n → ℤ := fun p => if p = i then 0 else (q p:ℤ)
    have hcast : (fun p => (e p:k)) = (fun p => if p = i then 0 else ((q p:ℤ):k)) := by
      funext p
      by_cases hp : p = i <;> simp [e,hp]
    rw [← hcast]
    exact h e (if_pos rfl)
  have haxis : (fun p => if p = i then 0 else u p) = u := by
    funext p
    by_cases hp : p = i
    · subst p
      rw [if_pos rfl,hu]
    · exact if_neg hp
  have he := hEval u
  rw [hzero,map_zero,haxis] at he
  exact he.symm

#print axioms printedCFEvalZeroAxis31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
