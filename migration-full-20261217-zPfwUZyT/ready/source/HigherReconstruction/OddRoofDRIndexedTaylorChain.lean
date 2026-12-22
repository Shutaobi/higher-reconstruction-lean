import HigherReconstruction.OddRoofDRIndexedTaylorLift

/-! Sum the checked input/output block equations. No square-zero property
is presupposed on either side, including the source binary operator. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant.SumLength.IndexedTensor
open scoped TensorProduct DirectSum Classical
set_option maxHeartbeats 450000
set_option Elab.async false

variable {k : Type} [CommSemiring k] (E : ℕ → Type)
  [∀ n, AddCommMonoid (E n)] [∀ n, Module k (E n)]
  (b : ∀ m, E (m+1) →ₗ[k] E m)

local notation "VE" => Carrier E
local notation "ιE" => DirectSum.lof k ℕ E

def binaryColumn : (n : ℕ) → E n →ₗ[k] VE
  | 0 => 0
  | m+1 => (ιE m).comp (b m)

def binaryDirect : VE →ₗ[k] VE := DirectSum.toModule k ℕ VE (binaryColumn E b)

theorem binaryDirect_zero (x : E 0) : binaryDirect E b (ιE 0 x)=0 := by
  rw [binaryDirect, DirectSum.toModule_lof, binaryColumn, LinearMap.zero_apply]

theorem binaryDirect_succ (n : ℕ) (x : E (n+1)) :
    binaryDirect E b (ιE (n+1) x) = ιE n (b n x) := by
  rw [binaryDirect, DirectSum.toModule_lof, binaryColumn, LinearMap.comp_apply]

variable (G : ℕ → Type) [∀ m, AddCommMonoid (G m)] [∀ m, Module k (G m)]
  (F : ∀ n m, E n →ₗ[k] G m)
local notation "VG" => Carrier G
local notation "πG" => projection (k:=k) G

theorem taylorTotal_chain
    (short : ∀ n m, n<m → F n m=0)
    (D : VG →ₗ[k] VG) (U : ∀ m, G m →ₗ[k] G m) (B : ∀ m, G (m+1) →ₗ[k] G m)
    (readD : ∀ m, (πG m).comp D = (U m).comp (πG m) + (B m).comp (πG (m+1)))
    (atZero : ∀ m, (U m).comp (F 0 m) + (B m).comp (F 0 (m+1)) = 0)
    (atSucc : ∀ n m, (U m).comp (F (n+1) m) + (B m).comp (F (n+1) (m+1)) =
      (F n m).comp (b n)) :
    D.comp (taylorTotal E G F) = (taylorTotal E G F).comp (binaryDirect E b) := by
  apply DirectSum.linearMap_ext
  intro n
  apply LinearMap.ext
  intro x
  apply DirectSum.ext_component k
  intro m
  change ((πG m).comp D) (taylorTotal E G F (ιE n x)) =
    πG m (taylorTotal E G F (binaryDirect E b (ιE n x)))
  rw [readD,LinearMap.add_apply,LinearMap.comp_apply,LinearMap.comp_apply,
    taylorTotal_read E G F short,taylorTotal_read E G F short]
  cases n with
  | zero =>
    rw [binaryDirect_zero,map_zero,map_zero]
    exact LinearMap.congr_fun (atZero m) x
  | succ n =>
    rw [binaryDirect_succ,taylorTotal_read E G F short]
    exact LinearMap.congr_fun (atSucc n m) x

#print axioms binaryDirect_zero
#print axioms binaryDirect_succ
#print axioms taylorTotal_chain
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant.SumLength.IndexedTensor
