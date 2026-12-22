import HigherReconstruction.OddRoofDRIndexedTensorCuts

/-! Glue the two translated one-length-drop cuts on actual finite sums.
The zero-length and mismatched-length branches are proved here. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant.SumLength.IndexedTensor
open scoped TensorProduct DirectSum
variable {k : Type} [CommSemiring k] (G : ℕ → Type)
  [∀ i, AddCommMonoid (G i)] [∀ i, Module k (G i)]
  (C : ∀ l r : ℕ, G (l+r) →ₗ[k] (G l ⊗[k] G r))
local notation "V" => Carrier G
local notation "ι₁" => DirectSum.lof k ℕ G
local notation "π₂" => pairProjection (k:=k) G
local notation "Δ₁" => deconcat (k:=k) G C
local notation "id₀" => (LinearMap.id : V →ₗ[k] V)

set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 120000
set_option Elab.async false

theorem binary_cut_of_reads
  (D S : V →ₗ[k] V) (b : ∀ n, G (n+1) →ₗ[k] G n)
  (s : ∀ n, G n →ₗ[k] G n)
  (onZero : ∀ (z : G 0), D (ι₁ 0 z) = 0)
  (onSucc : ∀ (n : ℕ) (z : G (n+1)), D (ι₁ (n+1) z) = ι₁ n (b n z))
  (readBoundary : ∀ (l r : ℕ) (v : V ⊗[k] V),
    π₂ l r (((TensorProduct.map D id₀ + TensorProduct.map S D) : (V ⊗[k] V) →ₗ[k] (V ⊗[k] V)) v) =
      TensorProduct.map (b l) (LinearMap.id : G r →ₗ[k] G r) (π₂ (l+1) r v) +
        TensorProduct.map (s l) (b r) (π₂ l (r+1) v))
  (localCut : ∀ (l r : ℕ) (z : G ((l+r)+1)),
    C l r (b (l+r) z) =
      TensorProduct.map (b l) (LinearMap.id : G r →ₗ[k] G r)
        (inputCut (k:=k) G C ((l+r)+1) (l+1) r z) +
      TensorProduct.map (s l) (b r) (inputCut (k:=k) G C ((l+r)+1) l (r+1) z))
  (n l r : ℕ) (z : G n) :
    π₂ l r (Δ₁ (D (ι₁ n z))) =
      π₂ l r (((TensorProduct.map D id₀ + TensorProduct.map S D) : (V ⊗[k] V) →ₗ[k] (V ⊗[k] V)) (Δ₁ (ι₁ n z))) := by
  rw [readBoundary]
  cases n with
  | zero =>
    rw [onZero,map_zero,map_zero]
    simp only [deconcat_on_length,
      inputCut_other (k:=k) G C (show 0 ≠ (l+1)+r by omega),
      inputCut_other (k:=k) G C (show 0 ≠ l+(r+1) by omega),map_zero,zero_add]
  | succ n =>
    rw [onSucc]
    simp only [deconcat_on_length]
    by_cases h : n=l+r
    · subst n
      rw [inputCut_exact]
      exact localCut l r z
    · have eL : n+1 ≠ (l+1)+r := by omega
      have eR : n+1 ≠ l+(r+1) := by omega
      simp only [inputCut_other (k:=k) G C h,inputCut_other (k:=k) G C eL,
        inputCut_other (k:=k) G C eR,map_zero,zero_add]

theorem binary_coLeibniz_of_reads
  (D S : V →ₗ[k] V) (b : ∀ n, G (n+1) →ₗ[k] G n)
  (s : ∀ n, G n →ₗ[k] G n)
  (onZero : ∀ (z : G 0), D (ι₁ 0 z) = 0)
  (onSucc : ∀ (n : ℕ) (z : G (n+1)), D (ι₁ (n+1) z) = ι₁ n (b n z))
  (readBoundary : ∀ (l r : ℕ) (v : V ⊗[k] V),
    π₂ l r (((TensorProduct.map D id₀ + TensorProduct.map S D) : (V ⊗[k] V) →ₗ[k] (V ⊗[k] V)) v) =
      TensorProduct.map (b l) (LinearMap.id : G r →ₗ[k] G r) (π₂ (l+1) r v) +
        TensorProduct.map (s l) (b r) (π₂ l (r+1) v))
  (localCut : ∀ (l r : ℕ) (z : G ((l+r)+1)),
    C l r (b (l+r) z) =
      TensorProduct.map (b l) (LinearMap.id : G r →ₗ[k] G r)
        (inputCut (k:=k) G C ((l+r)+1) (l+1) r z) +
      TensorProduct.map (s l) (b r) (inputCut (k:=k) G C ((l+r)+1) l (r+1) z))
  :
    (Δ₁).comp D = ((TensorProduct.map D id₀ + TensorProduct.map S D) : (V ⊗[k] V) →ₗ[k] (V ⊗[k] V)).comp Δ₁ := by
  apply DirectSum.linearMap_ext
  intro n
  apply LinearMap.ext
  intro z
  apply pairProjection_ext (k:=k) G
  intro l r
  exact binary_cut_of_reads G C D S b s onZero onSucc readBoundary localCut n l r z

#print axioms binary_cut_of_reads
#print axioms binary_coLeibniz_of_reads
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant.SumLength.IndexedTensor
