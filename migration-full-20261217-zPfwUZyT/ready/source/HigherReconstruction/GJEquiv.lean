import HigherReconstruction.GJDecode

/-!
# H⁰ of the ordinary completed Ginzburg algebra as a k-algebra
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

open Ordinary

variable {V Z : Type u} [AddCommGroup V] [Module k V] [AddCommGroup Z] [Module k Z]

namespace Bilin

def descend {R : Bilin k V} {S : Bilin k Z} {I : Submodule k V} {K : Submodule k Z}
    (h : R.Two I) (g : S.Two K) (E : V ≃ₗ[k] Z)
    (hm : ∀ x y, E (R.mul x y) = S.mul (E x) (E y)) (hi : I.map E.toLinearMap = K) :
    h.quotient.carrier.T ≃ₐ[k] g.quotient.carrier.T := by
  apply h.quotient.equiv g.quotient (Submodule.Quotient.equiv I K E hi)
  intro x y
  obtain ⟨x,rfl⟩ := I.mkQ_surjective x
  obtain ⟨y,rfl⟩ := I.mkQ_surjective y
  exact congrArg K.mkQ (hm x y)

end Bilin

variable [Fintype J] {W : Series k J} (G : Gamma (bouquet J) W)

def h0 : (Coh.algebra G.dg).carrier.T ≃ₐ[k] (jacobi W).carrier.T :=
  Bilin.descend (Coh.two G.dg) (relations_two W) (coordinates G)
    (coordinates_mul G) (image G)

theorem h0_value (x : Coh.Z G.dg) :
    h0 G (Coh.classOf G.dg x) = (relations W).mkQ (decode G x) := rfl

theorem h0_series (P : Formal k J) :
    h0 G (Coh.classOf G.dg (cycleFor G _ (realize_mem G (readList k J P.val)))) =
      (relations W).mkQ P := by
  rw [h0_value]
  exact congrArg (relations W).mkQ (Subtype.ext (series_realize P.property))

#print axioms Bilin.descend
#print axioms h0
#print axioms h0_value
#print axioms h0_series
end HigherReconstruction.PCDual.GZ.Jacobi
