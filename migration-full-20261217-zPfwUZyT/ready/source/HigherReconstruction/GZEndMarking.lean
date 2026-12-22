import HigherReconstruction.PeifferStableMap
import Mathlib.LinearAlgebra.Pi
/-! # Actual finite block marking of the original endomorphism algebra -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition
open scoped Classical BigOperators
open Standard
universe u
variable {R M V : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    {N : V → Type u} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
    (a : M ≃ₗ[R] ∀ i, N i)
set_option maxHeartbeats 1200000
set_option maxRecDepth 3600

def block (j : V) : Module.End R M :=
  a.symm.toLinearMap.comp ((LinearMap.single R N j).comp ((LinearMap.proj j).comp a.toLinearMap))

theorem block_read (j i : V) (x : M) :
    a (block a j x) i = (Pi.single j (a x j) : ∀ i, N i) i := by
  simp only [block, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply, LinearMap.proj_apply, LinearMap.single_apply]

theorem block_diag (i : V) (x : M) : a (block a i x) i = a x i := by
  rw [block_read,Pi.single_eq_same]

theorem block_other {i j : V} (h : i ≠ j) (x : M) : a (block a j x) i = 0 := by
  rw [block_read, Pi.single_eq_of_ne h]

theorem block_idem (i : V) : block a i * block a i = block a i := by
  ext x
  apply a.injective
  funext j
  change a (block a i (block a i x)) j = a (block a i x) j
  rw [block_read,block_diag,← block_read]

theorem block_orth {i j : V} (h : i ≠ j) : block a i * block a j = 0 := by
  ext x
  apply a.injective
  funext l
  change a (block a i (block a j x)) l = a 0 l
  rw [block_read,block_other a h,map_zero]
  simp

theorem block_sum [Fintype V] : (∑ j, block a j) = (1 : Module.End R M) := by
  ext x
  apply a.injective
  funext i
  change a ((∑ j, block a j) x) i = a x i
  rw [LinearMap.sum_apply,map_sum]
  simp only [Finset.sum_apply]
  rw [Finset.sum_eq_single i]
  · exact block_diag a i x
  · intro j _ h; exact block_other a h.symm x
  · simp

/-- none is the chosen copy R; some j is the j-th summand of M. -/
def endMark : Option V → Module.End R (R × M)
  | none => (C R M).e
  | some j => push (block a j)

theorem endMark_free : endMark a none = (C R M).e := rfl

theorem endMark_idem (i : Option V) : endMark a i * endMark a i = endMark a i := by
  cases i with
  | none => exact (C R M).e_idem
  | some j =>
    change push (block a j) * push (block a j) = push (block a j)
    rw [← push_mul,block_idem]

theorem endMark_orth {i j : Option V} (h : i ≠ j) : endMark a i * endMark a j = 0 := by
  cases i <;> cases j
  · exact (h rfl).elim
  · apply LinearMap.ext; intro x; rfl
  · apply LinearMap.ext; intro x; change (0,block a _ 0) = (0,0); simp
  · rename_i i j
    change push (block a i) * push (block a j) = 0
    rw [← push_mul,block_orth a (fun eq => h (congrArg some eq))]
    apply LinearMap.ext; intro x; change (0,(0 : Module.End R M) x.2) = (0,0); simp

theorem endMark_total [Fintype V] : (∑ i, endMark a i) = 1 := by
  rw [Fintype.sum_option]
  change (C R M).e + (∑ i, push (block a i)) = 1
  let f : Module.End R M →+ Module.End R (R × M) := {
    toFun := push
    map_zero' := by apply LinearMap.ext; intro x; change (0,(0 : Module.End R M) x.2) = (0,0); simp
    map_add' := push_add }
  change (C R M).e + (∑ i, f (block a i)) = 1
  rw [← map_sum,block_sum]
  change (C R M).e + push 1 = 1
  rw [push_one,add_sub_cancel]

#print axioms endMark_idem
#print axioms endMark_orth
#print axioms endMark_total
end HigherReconstruction.FiniteQuotient.Recognition

