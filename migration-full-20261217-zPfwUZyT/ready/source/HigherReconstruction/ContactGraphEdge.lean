import HigherReconstruction.ExteriorCoordinates

/-! Basis independence of the actual finite edge contraction in the
graded-affine graph formula. The transformation of a dual coordinate
is the inverse transpose, not a separately chosen linear map. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.GraphEdge

open Module Finset
universe u
variable {k V W U : Type u} [Field k]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup U] [Module k U]
variable {I J : Type u} [Fintype I] [Fintype J]

def contract (b : Basis I k V) (T : Module.Dual k V →ₗ[k] V →ₗ[k] W) : W :=
  ∑ i, T (b.coord i) (b i)

theorem dual_expand (b : Basis I k V) (f : Module.Dual k V) :
    f = ∑ i, f (b i) • b.coord i := by
  apply LinearMap.ext
  intro x
  calc
    f x = f (∑ i, b.repr x i • b i) := by rw [b.sum_repr]
    _ = _ := by
      simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,
        Basis.coord_apply,smul_eq_mul]
      apply sum_congr rfl
      intro i _
      exact mul_comm _ _

theorem basis_independent (b : Basis I k V) (c : Basis J k V)
    (T : Module.Dual k V →ₗ[k] V →ₗ[k] W) : contract b T = contract c T := by
  unfold contract
  calc
    ∑ i, T (b.coord i) (b i) =
        ∑ i, ∑ j, (b.coord i) (c j) • T (c.coord j) (b i) := by
      apply sum_congr rfl
      intro i _
      conv_lhs => rw [dual_expand c (b.coord i)]
      simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply]
    _ = ∑ j, T (c.coord j) (c j) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      calc
        ∑ i, (b.coord i) (c j) • T (c.coord j) (b i) =
            T (c.coord j) (∑ i, (b.coord i) (c j) • b i) := by
          simp only [map_sum,map_smul]
        _ = _ := by simp only [Basis.coord_apply,b.sum_repr]

def pull (g : V ≃ₗ[k] U) (T : Module.Dual k U →ₗ[k] U →ₗ[k] W) :
    Module.Dual k V →ₗ[k] V →ₗ[k] W where
  toFun f := (T (f ∘ₗ g.symm.toLinearMap)) ∘ₗ g.toLinearMap
  map_add' f h := by
    change (T ((f+h) ∘ₗ g.symm.toLinearMap)) ∘ₗ g.toLinearMap =
      (T (f ∘ₗ g.symm.toLinearMap)) ∘ₗ g.toLinearMap +
      (T (h ∘ₗ g.symm.toLinearMap)) ∘ₗ g.toLinearMap
    rw [LinearMap.add_comp,map_add,LinearMap.add_comp]
  map_smul' a f := by
    change (T ((a • f) ∘ₗ g.symm.toLinearMap)) ∘ₗ g.toLinearMap =
      a • ((T (f ∘ₗ g.symm.toLinearMap)) ∘ₗ g.toLinearMap)
    rw [LinearMap.smul_comp,map_smul,LinearMap.smul_comp]

omit [Fintype I] in
theorem coordinate_inverse (g : V ≃ₗ[k] U) (b : Basis I k V) (i : I) :
    (b.map g).coord i = (b.coord i) ∘ₗ g.symm.toLinearMap := by
  ext x
  simp [Basis.coord_apply]

theorem covariance (g : V ≃ₗ[k] U) (b : Basis I k V) (c : Basis J k U)
    (T : Module.Dual k U →ₗ[k] U →ₗ[k] W) : contract c T = contract b (pull g T) := by
  rw [basis_independent c (b.map g)]
  unfold contract
  apply sum_congr rfl
  intro i _
  rw [coordinate_inverse]
  simp [pull]

#print axioms dual_expand
#print axioms basis_independent
#print axioms covariance
end HigherReconstruction.ContactFormal.GraphEdge
