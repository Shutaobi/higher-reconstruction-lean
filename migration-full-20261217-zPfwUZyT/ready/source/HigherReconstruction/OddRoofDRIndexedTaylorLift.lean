import HigherReconstruction.OddRoofDRIndexedTensorRead

/-! A finite-support total Taylor map. The columns have length ≤ input
length, so no completion in the tensor-length direction is used. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant.SumLength.IndexedTensor
open scoped TensorProduct DirectSum Classical
open Finset
set_option maxHeartbeats 420000
set_option Elab.async false

variable {k : Type} [CommSemiring k] (E G : ℕ → Type)
  [∀ n, AddCommMonoid (E n)] [∀ m, AddCommMonoid (G m)]
  [∀ n, Module k (E n)] [∀ m, Module k (G m)]
  (F : ∀ n m, E n →ₗ[k] G m)

local notation "VE" => Carrier E
local notation "VG" => Carrier G
local notation "ιE" => DirectSum.lof k ℕ E
local notation "ιG" => DirectSum.lof k ℕ G
local notation "πG" => projection (k:=k) G

def taylorColumn (n : ℕ) : E n →ₗ[k] VG :=
  ∑ m ∈ range (n+1), (ιG m).comp (F n m)

def taylorTotal : VE →ₗ[k] VG :=
  DirectSum.toModule k ℕ VG (taylorColumn E G F)

theorem taylorTotal_column (n : ℕ) (x : E n) :
    taylorTotal E G F (ιE n x) = ∑ m ∈ range (n+1), ιG m (F n m x) := by
  rw [taylorTotal,DirectSum.toModule_lof,taylorColumn]
  simp only [LinearMap.sum_apply,LinearMap.comp_apply]

theorem taylorTotal_read
    (short : ∀ n m, n<m → F n m=0) (n m : ℕ) (x : E n) :
    πG m (taylorTotal E G F (ιE n x)) = F n m x := by
  rw [taylorTotal_column,map_sum]
  unfold projection
  by_cases h : m ≤ n
  · rw [sum_eq_single m]
    · exact DirectSum.component.lof_self k _ _
    · intro j _ hj
      rw [DirectSum.component.of,dif_neg hj]
    · intro hm
      exact False.elim (hm (mem_range.mpr (Nat.lt_succ_of_le h)))
  · have e := Nat.lt_of_not_ge h
    rw [short n m e,LinearMap.zero_apply]
    apply sum_eq_zero
    intro j hj
    have hj' := mem_range.mp hj
    rw [DirectSum.component.of,dif_neg (show j ≠ m by omega)]

theorem taylorTotal_block (short : ∀ n m, n<m → F n m=0) (n m : ℕ) :
    (πG m).comp ((taylorTotal E G F).comp (ιE n)) = F n m :=
  LinearMap.ext (taylorTotal_read E G F short n m)

#print axioms taylorTotal_column
#print axioms taylorTotal_read
#print axioms taylorTotal_block
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant.SumLength.IndexedTensor
