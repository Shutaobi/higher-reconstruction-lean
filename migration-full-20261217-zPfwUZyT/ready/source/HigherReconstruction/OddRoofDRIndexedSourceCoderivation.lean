import HigherReconstruction.OddRoofDRIndexedSourceColumns
import HigherReconstruction.OddRoofDRIndexedTaylorChain
import HigherReconstruction.OddRoofDRIndexedBinaryCutGlue
import HigherReconstruction.OddRoofDRIndexedCutBoundary

/-! Binary source co-Leibniz and parity on direct sums, using the exact
V66A source and Taylor operators, not a replacement abstract complex. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant.SumLength.IndexedTensor
open scoped TensorProduct DirectSum Classical
set_option maxHeartbeats 500000
set_option Elab.async false

variable {k : Type} [CommSemiring k] (E : ℕ → Type)
  [∀ n, AddCommMonoid (E n)] [∀ n, Module k (E n)]
  (b : ∀ n, E (n+1) →ₗ[k] E n) (s : ∀ n, E n →ₗ[k] E n)

local notation "VE" => Carrier E
local notation "ιE" => DirectSum.lof k ℕ E
local notation "πE" => projection (k:=k) E
local notation "B₀" => binaryDirect E b
local notation "S₀" => DirectSum.lmap s
local notation "id₀" => (LinearMap.id : VE →ₗ[k] VE)

theorem binaryDirect_read (m : ℕ) :
    (πE m).comp B₀ = (b m).comp (πE (m+1)) := by
  apply DirectSum.linearMap_ext
  intro n
  apply LinearMap.ext
  intro x
  change πE m (B₀ (ιE n x)) = b m (πE (m+1) (ιE n x))
  unfold projection
  cases n with
  | zero =>
    rw [binaryDirect_zero,map_zero,DirectSum.component.of,
      dif_neg (show 0≠m+1 by omega),map_zero]
  | succ n =>
    rw [binaryDirect_succ]
    by_cases e : n=m
    · subst n
      rw [DirectSum.component.lof_self,DirectSum.component.lof_self]
    · rw [DirectSum.component.of,dif_neg e,DirectSum.component.of,
        dif_neg (show n+1≠m+1 by omega),map_zero]

theorem sourceDirect_coLeibniz
    (D : ∀ l r, E (l+r) →ₗ[k] (E l ⊗[k] E r))
    (C : ∀ n (a : Fin (n+1)), E n →ₗ[k] (E a.val ⊗[k] E (n-a.val)))
    (placed : ∀ n (a : Fin (n+1)), C n a = inputCut E D n a.val (n-a.val))
    (localCut : ∀ (l r : ℕ) (x : E ((l+r)+1)),
      D l r (b (l+r) x) =
        TensorProduct.map (b l) (LinearMap.id : E r →ₗ[k] E r)
          (inputCut E D ((l+r)+1) (l+1) r x) +
        TensorProduct.map (s l) (b r)
          (inputCut E D ((l+r)+1) l (r+1) x)) :
    (sourceDirect E C).comp B₀ =
      ((TensorProduct.map B₀ id₀ + TensorProduct.map S₀ B₀) :
        (VE ⊗[k] VE) →ₗ[k] (VE ⊗[k] VE)).comp (sourceDirect E C) := by
  rw [sourceDirect_eq E D C placed]
  have Sread (l : ℕ) : (πE l).comp S₀ = (s l).comp (πE l) := rfl
  exact binary_coLeibniz_of_reads E D B₀ S₀ b s
    (binaryDirect_zero E b) (binaryDirect_succ E b)
    (fun l r => boundary_projected E B₀ S₀ (b l) (b r) (s l)
      (binaryDirect_read E b l) (binaryDirect_read E b r) (Sread l)) localCut

variable (G : ℕ → Type) [∀ n, AddCommMonoid (G n)] [∀ n, Module k (G n)]
  (F : ∀ n m, E n →ₗ[k] G m)
local notation "πG" => projection (k:=k) G
local notation "F₀" => taylorTotal E G F

theorem taylorTotal_parity (short : ∀ n m, n<m → F n m=0)
    (R : Carrier G →ₗ[k] Carrier G) (r : ∀ m, G m →ₗ[k] G m)
    (readR : ∀ m, (πG m).comp R = (r m).comp (πG m))
    (squares : ∀ n m (x : E n), r m (F n m x) = F n m (s n x)) :
    R.comp F₀ = (F₀).comp S₀ := by
  apply DirectSum.linearMap_ext
  intro n
  apply LinearMap.ext
  intro x
  apply DirectSum.ext_component k
  intro m
  change ((πG m).comp R) (F₀ (ιE n x)) = πG m (F₀ (S₀ (ιE n x)))
  rw [readR,LinearMap.comp_apply,DirectSum.lmap_lof,
    taylorTotal_read E G F short,taylorTotal_read E G F short,squares]

#print axioms binaryDirect_read
#print axioms sourceDirect_coLeibniz
#print axioms taylorTotal_parity
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant.SumLength.IndexedTensor
