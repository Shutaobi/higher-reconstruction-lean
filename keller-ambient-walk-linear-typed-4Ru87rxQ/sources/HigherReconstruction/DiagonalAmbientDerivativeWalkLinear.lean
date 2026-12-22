import HigherReconstruction.DiagonalAmbientDerivativeWalkTwo
import HigherReconstruction.DiagonalWalkCycle

/-! # Literal multilinearity of the exact corrected ambient derivative

A variable slot in an empty prefix and suffix uses the same k-linear
homDerivative. If either side is nonempty, the word has length ≥ 2 and
the very same corrected cochain returns zero. No class model is assumed. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open Characteristic.Upper DiagonalRight DiagonalWeights
  FormalDiagonalHessian FormalSeriesPartial DiagonalPowerBoxes
open Table (Walk)
open Table.Walk

universe u v w
variable {k : Type u} [Field k] {I : Type v} [DecidableEq I] {F : P k I}
  {S : Type w} (probe : S → Probe (R k I) (PointRecovery.curvature F)) (j : I)
local notation "L" => (model (algebraMap k (R k I)) probe)
local notation "f" => (chartCorrectedTerms probe j)
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

/-- The chosen linear map is literal coefficient differentiation in
the lone slot and the zero linear map in every alternative. -/
theorem chartCorrected_linear : Multilinear f := by
  intro x y z d p n v u e
  by_cases long : 2 ≤ v.arity+(u.arity+1)
  · refine ⟨0,fun a => ?_⟩
    exact (chartCorrected_slot_many probe j v u e a long).trans
      (LinearMap.zero_apply _).symm
  · have hv : v.arity = 0 := by omega
    have hu : u.arity = 0 := by omega
    cases v with
    | cons a v =>
      rw [arity_cons] at hv
      omega
    | nil =>
      cases u with
      | cons a u =>
        rw [arity_cons] at hu
        omega
      | nil =>
        have hn : n = p := by simp only [deg_nil] at e; omega
        cases hn
        refine ⟨homDerivative (coordDeriv (R:=k) j) (probe x) (probe y) _,?_⟩
        intro a
        exact chartCorrectedTerms_one probe j a (by
          simp only [deg_cons,deg_nil]
          omega)

/-- A literal ambient HH¹ representative on the actual probe dg table,
not a choice of class model or a claimed comparison isomorphism. -/
def chartCorrectedCycle (h : coordDeriv (R:=k) j F = 0) : Cycle L 1 :=
  ⟨f,chartCorrected_linear probe j,chartCorrected_closed probe j h⟩

theorem chartCorrectedCycle_terms (h : coordDeriv (R:=k) j F = 0)
    {x y : S} {n : ℤ} (u : Walk L x y) (e : u.deg+1=n) :
    (chartCorrectedCycle probe j h).terms u e = f u e := rfl

#print axioms chartCorrected_linear
#print axioms chartCorrectedCycle
#print axioms chartCorrectedCycle_terms

end HigherReconstruction.PointRecovery.Morita.Z2
end
