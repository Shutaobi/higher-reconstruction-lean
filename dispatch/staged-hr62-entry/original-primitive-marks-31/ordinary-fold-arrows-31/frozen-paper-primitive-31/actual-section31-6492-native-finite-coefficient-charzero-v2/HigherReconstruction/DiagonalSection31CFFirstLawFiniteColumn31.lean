import HigherReconstruction.DiagonalSection31CFFirstFiniteColumn31

/-! The already compiled Laurent Law has a unique finite symbolic column
on the native exterior/Laurent basis. Polynomial evaluation on the
column is defined for every scalar input, so the half substitution
cannot change support or depend on the presentation of Law. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
variable {k I J : Type} [Field k] [Fintype I] [DecidableEq I]
variable (P : Palette k I)

theorem printedCFFirstLawFiniteColumn31 [CharZero k] {f : (J → ℤ) → Exterior k I} (hf : Law f) :
    ∃ F : PrintedCFFirstFiniteColumn31 P J, ∀ e : J → ℤ,
      printedCFFirstFiniteEval31 P (fun j => (e j:k)) F = P.basic.repr (f e) := by
  induction hf with
  | pure p x =>
      exact ⟨printedCFFirstFiniteAtom31 P p x,fun e => printedCFFirstFiniteAtom_eval31 P e p x⟩
  | plus _ _ h₁ h₂ =>
      obtain ⟨a,ha⟩ := h₁
      obtain ⟨b,hb⟩ := h₂
      refine ⟨a+b,fun e => ?_⟩
      rw [map_add,ha e,hb e,map_add]

theorem printedCFFirstFiniteColumn_unique31 [CharZero k]
    (F G : PrintedCFFirstFiniteColumn31 P J)
    (h : ∀ e : J → ℤ,
      printedCFFirstFiniteEval31 P (fun j => (e j:k)) F =
        printedCFFirstFiniteEval31 P (fun j => (e j:k)) G) : F = G := by
  apply Finsupp.ext
  intro y
  apply sub_eq_zero.mp
  apply nat_grid
  intro u
  have hu := congrArg (fun c : (P.S × ℤ) →₀ k => c y) (h (fun j => (u j:ℤ)))
  simp only [printedCFFirstFiniteEval_at31] at hu
  simpa only [atZ,map_sub,sub_eq_zero] using hu

#print axioms printedCFFirstLawFiniteColumn31
#print axioms printedCFFirstFiniteColumn_unique31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
