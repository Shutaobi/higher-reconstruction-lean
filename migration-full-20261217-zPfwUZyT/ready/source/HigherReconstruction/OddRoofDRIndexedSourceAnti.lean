import HigherReconstruction.OddRoofDRIndexedTaylorChain

/-! Reflect oddness across a faithful triangular comparison without
assuming the comparison is invertible on all tensor lengths. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant.SumLength.IndexedTensor
open scoped DirectSum Classical
set_option maxHeartbeats 480000
set_option Elab.async false
variable {k : Type} [Field k] (E G : ℕ → Type)
  [∀ n, AddCommGroup (E n)] [∀ m, AddCommGroup (G m)]
  [∀ n, Module k (E n)] [∀ m, Module k (G m)]
  (b : ∀ n, E (n+1) →ₗ[k] E n) (s : ∀ n, E n →ₗ[k] E n)
  (F : ∀ n m, E n →ₗ[k] G m)
local notation "ιE" => DirectSum.lof k ℕ E
local notation "πG" => projection (k:=k) G
local notation "B₀" => binaryDirect E b
local notation "S₀" => DirectSum.lmap s
local notation "F₀" => taylorTotal E G F

theorem binaryDirect_anti
    (short : ∀ n m, n<m → F n m=0)
    (diag : ∀ n, Function.Injective (F (n+1) (n+1)))
    (D R : Carrier G →ₗ[k] Carrier G)
    (anti : D.comp R = (-1:k) • (R.comp D))
    (chain : D.comp F₀ = (F₀).comp B₀)
    (even : R.comp F₀ = (F₀).comp S₀)
    (atOne : b 0 = 0) :
    (B₀).comp S₀ = (-1:k) • ((S₀).comp B₀) := by
  have wrapped (x : Carrier E) :
      F₀ (B₀ (S₀ x)) = (-1:k) • F₀ (S₀ (B₀ x)) := by
    have c (z : Carrier E) : D (F₀ z) = F₀ (B₀ z) := LinearMap.congr_fun chain z
    have e (z : Carrier E) : R (F₀ z) = F₀ (S₀ z) := LinearMap.congr_fun even z
    rw [← c,← e,← e,← c]
    exact LinearMap.congr_fun anti (F₀ x)
  apply DirectSum.linearMap_ext
  intro n
  apply LinearMap.ext
  intro x
  change B₀ (S₀ (ιE n x)) = (-1:k) • S₀ (B₀ (ιE n x))
  rw [DirectSum.lmap_lof]
  cases n with
  | zero => rw [binaryDirect_zero,binaryDirect_zero,map_zero,smul_zero]
  | succ n =>
    rw [binaryDirect_succ,binaryDirect_succ,DirectSum.lmap_lof]
    cases n with
    | zero => simp only [atOne,LinearMap.zero_apply,map_zero,smul_zero]
    | succ n =>
      have h := congrArg (πG (n+1)) (wrapped (ιE (n+1+1) x))
      rw [DirectSum.lmap_lof,binaryDirect_succ,binaryDirect_succ,
        DirectSum.lmap_lof,map_smul,taylorTotal_read E G F short,
        taylorTotal_read E G F short] at h
      rw [← map_smul]
      apply congrArg (ιE (n+1))
      apply diag n
      rw [map_smul]
      exact h

#print axioms binaryDirect_anti
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant.SumLength.IndexedTensor
