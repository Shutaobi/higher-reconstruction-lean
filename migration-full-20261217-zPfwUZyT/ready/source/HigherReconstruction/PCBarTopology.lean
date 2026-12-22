import HigherReconstruction.PCBarProduct
import HigherReconstruction.PCProductTopology

/-!
# Changing scalars does not change the bar neighbourhoods

We prove equalities of linear topologies before using the R-completed
tensor. In particular the product-coordinate kernel filtration on P is
precisely the kernel filtration from the k-tensor inverse system.
-/
noncomputable section
namespace HigherReconstruction.PCTensor.Bar
open HigherReconstruction.CompletedBarUnitInsertion
open HigherReconstruction.CompletedBarUnitLimit
open HigherReconstruction.CompletedBarAdicTower
open HigherReconstruction.CompletedBarAdicProducts
open HigherReconstruction.CompletedBarBirthLimit
open HigherReconstruction.CompletedBarSplitCoordinates
open scoped TensorProduct
universe u
variable (k R N M : Type u) [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup N] [Module k N] [Module R N] [IsScalarTower k R N]
  [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M]
variable (I : Ideal R)


theorem module_topology :
    (adicBasis I M).topology = (moduleChart k R M I).basis.topology := by
  apply same_topology
  intro n x
  exact (Submodule.Quotient.mk_eq_zero (ModulePower R M I n)).symm

theorem ring_topology :
    (adicBasis I R).topology = (ringChart k R I).basis.topology := by
  apply same_topology
  intro n x
  rw [power_eq]
  exact Ideal.Quotient.eq_zero_iff_mem.symm

theorem left_topology (q : ℕ) :
    (leftChart k R N I q).basis.topology =
      pointTopology (fun x : Complete k R N I q => x.val) :=
  Chart.topology_eq (leftChart k R N I q)

theorem one_continuous (q : ℕ) :
    @Continuous _ _ (completedTopology (leftChart k R N I q).basis (ringChart k R I).basis)
      (leftChart k R N I (q+1)).basis.topology (oneEquiv k R N I q) := by
  rw [left_topology]
  exact Chart.limit_continuous (leftChart k R N I q) (ringChart k R I)

theorem one_symm_continuous (q : ℕ) :
    @Continuous _ _ (leftChart k R N I (q+1)).basis.topology
      (completedTopology (leftChart k R N I q).basis (ringChart k R I).basis)
      (oneEquiv k R N I q).symm := by
  rw [left_topology]
  exact Chart.inverse_continuous (leftChart k R N I q) (ringChart k R I)

variable [∀ i : ℕ, FiniteDimensional k (RingQuot R I i)]
  [∀ i : ℕ, FiniteDimensional k (ModuleQuot R N I i)]
  [IsAdicComplete I R]


theorem product_kernel (q n : ℕ) (x : Complete k R N I (q+1)) :
    letI := positiveModule k R N I q
    x ∈ (prodBasis I (productEquivR k R N I q) (arrival k R N I q)).atLevel n ↔ x.val n = 0 := by
  letI := positiveModule k R N I q
  have he (c : Visible (leftStep k R N I q) n) :
      productEquivR k R N I q x c.val ∈ (I ^ n : Ideal R) ↔
        tensorCoord (Y:=RingQuot R I) (leftStep k R N I q) (leftStep_surjective k R N I q) n
          (x.val n) c = 0 := by
    rw [← positiveSeen k R N I q n x c]
    exact Ideal.Quotient.eq_zero_iff_mem.symm
  apply (visible_ker I (productEquivR k R N I q) (arrival k R N I q) n x).trans
  constructor
  · intro hx
    apply (tensorCoord (Y:=RingQuot R I) (leftStep k R N I q) (leftStep_surjective k R N I q) n).injective
    rw [map_zero]
    exact funext fun c => (he c).mp (hx c)
  · intro hx c
    apply (he c).mpr
    rw [hx,map_zero]
    rfl

theorem product_topology (q : ℕ) :
    letI := positiveModule k R N I q
    (prodBasis I (productEquivR k R N I q) (arrival k R N I q)).topology =
      (leftChart k R N I (q+1)).basis.topology := by
  letI := positiveModule k R N I q
  apply same_topology
  exact product_kernel k R N I q

theorem as_product_continuous (q : ℕ) :
    @Continuous _ _ (leftChart k R N I (q+1)).basis.topology
      (productTopology I (ProductIndex k R N I q)) (positiveProduct k R N I q) := by
  letI := positiveModule k R N I q
  rw [← product_topology]
  exact forward_continuous I (productEquivR k R N I q) (arrival k R N I q)

theorem as_product_symm_continuous (q : ℕ) :
    @Continuous _ _ (productTopology I (ProductIndex k R N I q))
      (leftChart k R N I (q+1)).basis.topology (positiveProduct k R N I q).symm := by
  letI := positiveModule k R N I q
  letI := visible_finite k R N I q
  rw [← product_topology]
  exact inverse_continuous I (productEquivR k R N I q) (arrival k R N I q)

#print axioms module_topology
#print axioms ring_topology
#print axioms one_continuous
#print axioms one_symm_continuous
#print axioms product_kernel
#print axioms product_topology
#print axioms as_product_continuous
#print axioms as_product_symm_continuous
end HigherReconstruction.PCTensor.Bar

