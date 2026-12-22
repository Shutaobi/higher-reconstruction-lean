import HigherReconstruction.GSMorphism
import HigherReconstruction.GSInverse

/-!
# Any two minimal presentations of a separated algebra lift to a genuine isomorphism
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

theorem composite_unit (h : RadSep A) :
    Function.Bijective ((q.lift p).comp (p.lift q)) := by
  apply Substitution.tangent_bijective
  intro x
  apply p.minimal
  rw [map_sub,AlgHom.comp_apply,q.lift_value _ h,p.lift_value _ h,sub_self]

theorem lift_bijective (h : RadSep A) : Function.Bijective (p.lift q) := by
  refine ⟨?_,?_⟩
  · intro x y he
    exact (p.composite_unit q h).1 (congrArg (q.lift p) he)
  · intro y
    obtain ⟨x,hx⟩ := (q.composite_unit p h).2 y
    exact ⟨q.lift p x,hx⟩

def equiv (h : RadSep A) : Free k J ≃ₐ[k] Free k K :=
  AlgEquiv.ofBijective _ (p.lift_bijective q h)

theorem equiv_letter (h : RadSep A) (a : J) :
    p.equiv q h (letter k a) = p.loopLift q a := p.lift_letter q a

theorem equiv_value (h : RadSep A) (x : Free k J) :
    q.ρ (p.equiv q h x) = p.ρ x := p.lift_value q h x

theorem equiv_inverse_value (h : RadSep A) (x : Free k K) :
    p.ρ ((p.equiv q h).symm x) = q.ρ x := by
  rw [←p.equiv_value q h,AlgEquiv.apply_symm_apply]

theorem equiv_order (h : RadSep A) (n : ℕ) (x : Free k J) :
    Van n (p.equiv q h x) ↔ Van n x := by
  rw [←power_iff,←power_iff]
  exact (freePres k J).equiv_iff (p.equiv q h) x n

theorem equiv_kernel (h : RadSep A) (x : Free k J) :
    q.ρ (p.equiv q h x) = 0 ↔ p.ρ x = 0 := by rw [p.equiv_value]

#print axioms equiv
#print axioms equiv_order
#print axioms equiv_kernel
end MinPres
end HigherReconstruction.PCDual.GZ.Jacobi
