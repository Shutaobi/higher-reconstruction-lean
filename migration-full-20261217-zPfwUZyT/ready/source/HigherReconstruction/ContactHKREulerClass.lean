import HigherReconstruction.ContactHKREulerCocycle

/-! Evaluation at the actual period vanishes on all degree-zero
boundaries. Thus Euler is genuinely nonzero in absolute Hochschild
cohomology, not only on the small diagonal model. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR
open HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.BarDesuspension
open Finset Finsupp
variable {k I : Type*} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable (P : Palette k I)

abbrev uz : P.S × ℤ := (P.u,1)

theorem period_g : wt false P.g (uz P) = 1 := by
  simp [wt,step,P.unit_grade]

theorem period_central (x : Exterior k I) : P.basic (uz P) * x = x * P.basic (uz P) := by
  rw [P.basic_eq]
  change (period k 1 • (1:Exterior k I))*x = x*(period k 1 • (1:Exterior k I))
  rw [smul_mul_assoc,mul_smul_comm,one_mul,mul_one]

theorem boundary_at_period {f : Co k (P.S × ℤ)}
    (h : HigherReconstruction.Characteristic.ArrayGraded (wt false P.g) (-1) f) :
    δ (dg₀ P) (-1) f [uz P] = 0 := by
  rw [δ_eval,dg₀_m]
  simp [differential,bracket,brace,aux,allCuts,splits,mu₀,
    HigherReconstruction.BarTriangular.degree,period_g,sign_zero,sign_neg_one]
  simp only [Finsupp.linearCombination_apply,Finsupp.sum]
  simp only [smul_zero,Finset.sum_const_zero,zero_sub,← sub_eq_add_neg,sub_eq_zero]
  apply sum_congr rfl
  intro x hx
  have hg : wt false P.g x = -1 := by
    simpa [HigherReconstruction.BarTriangular.degree] using h [] x hx
  rw [hg,sign_neg_one,sign_one,period_central P]

theorem euler_not_boundary :
    ¬ ∃ f : Co k (P.S × ℤ),
      HigherReconstruction.Characteristic.ArrayGraded (wt false P.g) (-1) f ∧
        δ (dg₀ P) (-1) f = eulerArray P := by
  rintro ⟨f,h,e⟩
  have c := boundary_at_period P h
  rw [e,eulerArray] at c
  have E := congrArg (fun x : (P.S × ℤ) →₀ k => x (uz P)) c
  simp [uz] at E

#print axioms boundary_at_period
#print axioms euler_not_boundary
end HigherReconstruction.ContactFormal.HKR
