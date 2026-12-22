import HigherReconstruction.OddRoofDRIndexedTaylorChain

/-! Reflection of square zero for a strictly one-step length drop. The
positive diagonal controls each input; no injectivity at length zero or
surjectivity of a global Taylor series is required. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant.SumLength.IndexedTensor
open scoped DirectSum Classical
set_option maxHeartbeats 450000
set_option Elab.async false

variable {k : Type} [CommSemiring k] (E G : ℕ → Type)
  [∀ n, AddCommMonoid (E n)] [∀ m, AddCommMonoid (G m)]
  [∀ n, Module k (E n)] [∀ m, Module k (G m)]
  (b : ∀ n, E (n+1) →ₗ[k] E n)
  (F : ∀ n m, E n →ₗ[k] G m)
local notation "ιE" => DirectSum.lof k ℕ E
local notation "πG" => projection (k:=k) G
local notation "B₀" => binaryDirect E b
local notation "F₀" => taylorTotal E G F

theorem binary_blocks_square
    (short : ∀ n m, n<m → F n m=0)
    (diag : ∀ n, Function.Injective (F (n+1) (n+1)))
    (D : Carrier G →ₗ[k] Carrier G) (sq : D.comp D=0)
    (chain : D.comp F₀ = (F₀).comp B₀)
    (atOne : b 0=0) (n : ℕ) : (b n).comp (b (n+1)) = 0 := by
  cases n with
  | zero => rw [atOne,LinearMap.zero_comp]
  | succ n =>
    have vanish : (F₀).comp ((B₀).comp B₀) = 0 := by
      calc
        _ = ((F₀).comp B₀).comp B₀ := rfl
        _ = D.comp ((F₀).comp B₀) :=
          congrArg (fun f : Carrier E →ₗ[k] Carrier G => f.comp B₀) chain.symm
        _ = (D.comp D).comp F₀ :=
          congrArg (fun f : Carrier E →ₗ[k] Carrier G => D.comp f) chain.symm
        _ = 0 := by rw [sq,LinearMap.zero_comp]
    apply LinearMap.ext
    intro x
    apply diag n
    have h := congrArg (πG (n+1)) (LinearMap.congr_fun vanish (ιE (n+1+1+1) x))
    rw [LinearMap.comp_apply, LinearMap.comp_apply, binaryDirect_succ,binaryDirect_succ,
      taylorTotal_read E G F short,LinearMap.zero_apply,map_zero] at h
    rw [LinearMap.zero_apply,map_zero]
    exact h

theorem binary_direct_square
    (blocks : ∀ n, (b n).comp (b (n+1)) = 0) :
    (B₀).comp B₀ = 0 := by
  apply DirectSum.linearMap_ext
  intro n
  apply LinearMap.ext
  intro x
  change B₀ (B₀ (ιE n x)) = 0
  cases n with
  | zero => rw [binaryDirect_zero,map_zero]
  | succ n =>
    rw [binaryDirect_succ]
    cases n with
    | zero => rw [binaryDirect_zero]
    | succ n =>
      have z : b n (b (n+1) x) = 0 := LinearMap.congr_fun (blocks n) x
      rw [binaryDirect_succ,z,map_zero]

#print axioms binary_blocks_square
#print axioms binary_direct_square
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant.SumLength.IndexedTensor
