import HigherReconstruction.GJTheorem

/-!
# Descending a character through a two-sided linear ideal
-/
noncomputable section
namespace HigherReconstruction.PCDual.GZ
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.CompletedQuotient
open HigherReconstruction.CompletedGinzburg
open HigherReconstruction.CompletedPathProduct (sumCuts sumCuts_congr sumCuts_zero
  sumCuts_only_first wordDegree)
open HigherReconstruction.Moser
open scoped TensorProduct Classical
universe u
variable {k I J : Type u} [Field k] (q : GradedQuiver I J) (e : I)

namespace Jacobi.Bilin
variable {V : Type u} [AddCommGroup V] [Module k V]
    {R : Bilin k V} {K : Submodule k V} (h : R.Two K)
    (f : V →ₗ[k] k) (h1 : f R.one = 1) (hm : ∀ x y, f (R.mul x y) = f x * f y)
    (hk : K ≤ LinearMap.ker f)

def character : h.quotient.carrier.T →ₐ[k] k where
  toFun := K.liftQ f hk
  map_one' := h1
  map_zero' := map_zero _
  map_add' := map_add _
  map_mul' := by
    intro x y
    obtain ⟨x,rfl⟩ := K.mkQ_surjective x
    obtain ⟨y,rfl⟩ := K.mkQ_surjective y
    exact hm x y
  commutes' := by
    intro c
    change f (c • R.one) = c
    rw [map_smul,h1,smul_eq_mul,mul_one]

theorem character_mk (x : V) : character h f h1 hm hk (K.mkQ x) = f x := rfl

#print axioms character
#print axioms character_mk
end Jacobi.Bilin
end HigherReconstruction.PCDual.GZ
