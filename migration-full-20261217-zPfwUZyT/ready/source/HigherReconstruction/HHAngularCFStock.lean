import HigherReconstruction.HHAngularCFColours

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 125000
set_option linter.unusedSectionVars false
universe z
variable {K : Type z} {k I : Type} [Field K] [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b m : ℕ}
namespace Angle
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.OddLaurent
open HigherReconstruction.HHBarMap
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic
open HigherReconstruction.BarTriangular
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open PolyComparison.Flow
namespace Motion
variable {P : Palette k I} {J : Type}
open HigherReconstruction.BarCoderivation MvPolynomial
open Weight (Key)

variable {n W : ℕ} {R : Grid.Table P}
open PolyComparison
namespace Stokes
open Finset
namespace Configuration



namespace Cross


section
variable {D : Type} [DecidableEq D] [Fintype D]

def remaining (a : D → ℕ) (dv : D) : D → ℕ := fun u =>
  if u = dv then a u - 1 else a u

/-- Multiply the derivative coefficients while consuming one
dual letter at a time, finally project to dual degree zero. -/
def consume (a : D → ℕ) : List D → ℕ
  | [] => if a = 0 then 1 else 0
  | dv::w => a dv * consume (remaining a dv) w

def matchesAll (a : D → ℕ) (w : List D) : Prop :=
  ∀ dv, w.count dv = a dv

theorem matches_cons {a : D → ℕ} {w : List D} {dv : D} (h : 0 < a dv) :
    matchesAll a (dv::w) ↔ matchesAll (remaining a dv) w := by
  unfold matchesAll
  apply forall_congr'
  intro u
  by_cases e : u = dv
  · subst u
    simp [remaining]
    omega
  · simp [remaining,e,Ne.symm e]

theorem remaining_factorial {a : D → ℕ} {dv : D} (h : 0 < a dv) :
    a dv * ∏ u, (remaining a dv u).factorial = ∏ u, (a u).factorial := by
  rw [← mul_prod_erase _ (fun u => (remaining a dv u).factorial) (mem_univ dv),
    ← mul_prod_erase _ (fun u => (a u).factorial) (mem_univ dv),← mul_assoc]
  congr 1
  · rw [remaining,if_pos rfl]
    conv => rhs; rw [← Nat.sub_add_cancel h,Nat.factorial_succ,Nat.sub_add_cancel h]
  · apply prod_congr rfl
    intro u hu
    rw [remaining,if_neg (mem_erase.mp hu).1]

theorem consume_formula (a : D → ℕ) (w : List D) :
    consume a w = if matchesAll a w then ∏ u,(a u).factorial else 0 := by
  induction w generalizing a with
  | nil =>
    have e : matchesAll a [] ↔ a = 0 := by
      simp only [matchesAll,List.count_nil]
      rw [funext_iff]
      exact forall_congr' fun _ => eq_comm
    rw [consume,e]
    by_cases h : a = 0
    · simp [h]
    · simp [h]
  | cons dv w ih =>
    rw [consume,ih]
    by_cases h : 0 < a dv
    · rw [matches_cons h]
      split
      · exact remaining_factorial h
      · exact mul_zero _
    · have no : ¬matchesAll a (dv::w) := by
        intro e
        have x := e dv
        simp only [List.count_cons_self] at x
        omega
      rw [if_neg no,Nat.eq_zero_of_not_pos h,zero_mul]

#print axioms matches_cons
#print axioms remaining_factorial
#print axioms consume_formula
end
end Cross
end Configuration
end Stokes
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
