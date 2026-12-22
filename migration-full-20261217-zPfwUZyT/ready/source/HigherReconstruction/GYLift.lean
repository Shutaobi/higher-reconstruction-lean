import HigherReconstruction.GYCotangent
import HigherReconstruction.GYSeparated

/-!
# A chosen lift of any minimal loop system has invertible linear part
-/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Jacobi
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.Moser
open HigherReconstruction.CompletedPathProduct (sumCuts sumCuts_congr sumCuts_zero
  sumCuts_only_first wordDegree sumCuts_add sumCuts_mul_left sumCuts_mul_right)
open scoped TensorProduct Classical
universe u
variable {k J : Type u} [Field k]

variable {A B : Type u} [Ring A] [Algebra k A] [Ring B] [Algebra k B]

namespace MinPres
variable {K : Type u} [Fintype J] [Fintype K] (p : MinPres k J A) (q : MinPres k K A)

/-- The linear transition is canonical, even though the power series lifting it need not be. -/
def transition : (J → k) ≃ₗ[k] (K → k) := p.cotangent.trans q.cotangent.symm

theorem transition_value {a : J} {x : Free k K}
    (hx : q.ρ x = p.ρ (letter k a)) :
    p.transition q (Pi.single a 1) = first k K x := by
  have hv : Van 1 x := (q.reflects_radical x).mp (by rw [hx];exact p.rad_letter a)
  apply q.cotangent.injective
  change q.cotangent (q.cotangent.symm (p.cotangent _)) = q.linearC _
  rw [LinearEquiv.apply_symm_apply,p.cotangent_letter,q.linearC_first _ hv,cot_eq,hx,sub_self]
  exact Submodule.zero_mem _

def loopLift (a : J) : Free k K := Classical.choose (q.onto (p.ρ (letter k a)))

omit [Fintype K] in
theorem loopLift_value (a : J) : q.ρ (p.loopLift q a) = p.ρ (letter k a) :=
  Classical.choose_spec (q.onto _)

theorem loopLift_zero (a : J) : Van 1 (p.loopLift q a) := by
  rw [←q.reflects_radical,p.loopLift_value]
  exact p.rad_letter a

theorem loopLift_first (a : J) : first k K (p.loopLift q a) = p.transition q (Pi.single a 1) :=
  (p.transition_value q (p.loopLift_value q a)).symm

#print axioms loopLift_first
#print axioms loopLift_zero
end MinPres
end HigherReconstruction.PCDual.GZ.Jacobi
