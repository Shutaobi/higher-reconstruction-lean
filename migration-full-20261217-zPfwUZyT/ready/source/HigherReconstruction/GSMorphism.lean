import HigherReconstruction.GSHom
import HigherReconstruction.GSUnique

/-!
# Power-series lifts commuting with the actual quotient maps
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

def lift : Free k J →ₐ[k] Free k K := Substitution.hom (p.loopLift_zero q)

theorem lift_letter (a : J) : p.lift q (letter k a) = p.loopLift q a :=
  Substitution.hom_letter _ _

theorem lift_jet {x : Free k J} {n : ℕ} (hx : Van n x) : Van n (p.lift q x) :=
  Substitution.ordered (p:=p.lift q)
    (fun a => by rw [p.lift_letter];exact p.loopLift_zero q a) hx

theorem lift_value (h : RadSep A) (x : Free k J) : q.ρ (p.lift q x) = p.ρ x := by
  apply Substitution.agree (p:=p.ρ) (q:=q.ρ.comp (p.lift q)) h p.rad_letter
  intro a
  change q.ρ (p.lift q (letter k a)) = _
  rw [p.lift_letter,p.loopLift_value]

theorem lift_first (h : RadSep A) (x : Free k J) (hx : Van 1 x) :
    first k K (p.lift q x) = p.transition q (first k J x) := by
  apply q.cotangent.injective
  change q.linearC _ = q.cotangent (q.cotangent.symm (p.linearC _))
  rw [LinearEquiv.apply_symm_apply,q.linearC_first _ (p.lift_jet q hx),p.linearC_first _ hx,
    cot_eq,p.lift_value q h,sub_self]
  exact Submodule.zero_mem _

#print axioms lift_value
#print axioms lift_first
end MinPres
end HigherReconstruction.PCDual.GZ.Jacobi
