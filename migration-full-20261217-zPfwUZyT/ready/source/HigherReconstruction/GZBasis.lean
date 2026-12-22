import HigherReconstruction.GZCore

/-!
# A weakly continuous linear path chart gives the full test basis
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

open HigherReconstruction.PCTensor
variable {V Y : Type u} [AddCommGroup V] [Module k V]

/-- Continuity is the usual product topology into discrete coefficients,
given by continuity of each coordinate. -/
structure Chart (k V Y : Type u) [Field k] [AddCommGroup V] [Module k V] where
  values : Dual k V ≃ₗ[k] (Y → k)
  cont : ∀ y, @Continuous _ _ (weak k V) ⊥ (fun x => values x y)

namespace Chart
variable (L : Chart k V Y)

theorem exists_test (y : Y) : ∃ v : V, ∀ x, L.values x y = x v :=
  continuous_eval_only ((LinearMap.proj y).comp L.values.toLinearMap) (L.cont y)

def test (y : Y) : V := (L.exists_test y).choose

theorem test_value (x : Dual k V) (y : Y) : x (L.test y) = L.values x y :=
  ((L.exists_test y).choose_spec x).symm

theorem independent : LinearIndependent k L.test := by
  apply linearIndependent_iff'.mpr
  intro s f hf y hy
  let x := L.values.symm (fun i => if i=y then 1 else 0)
  have he := congrArg x hf
  rw [map_sum,map_zero] at he
  simpa [map_smul,L.test_value,x,hy] using he

theorem spanning : ⊤ ≤ Submodule.span k (Set.range L.test) := by
  intro v _
  apply separates
  intro f hf
  have hz : L.values f = L.values 0 := by
    rw [map_zero];funext y
    exact (L.test_value f y).symm.trans (hf _ (Submodule.subset_span ⟨y,rfl⟩))
  rw [L.values.injective hz];rfl

def basis : Module.Basis Y k V := Module.Basis.mk L.independent L.spanning

theorem value (x : Dual k V) (y : Y) : x (L.basis y) = L.values x y := by
  rw [basis,Module.Basis.mk_apply,L.test_value]

#print axioms independent
#print axioms spanning
#print axioms value
end Chart
end HigherReconstruction.PCDual.GZ
