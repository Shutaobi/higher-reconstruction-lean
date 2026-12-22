import HigherReconstruction.OddRoofDRIndexedTensorCuts

/-! Glue actual same-length cuts to a finite-sum co-Leibniz law.
Inputs are a fixed local cut at matching length and bidegree reads;
the off-length case follows from the checked antidiagonal. -/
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

theorem unary_cut_of_reads
  (D S : V →ₗ[k] V) (u s : ∀ n, G n →ₗ[k] G n)
  (onLength : ∀ (n : ℕ) (z : G n), D (ι₁ n z) = ι₁ n (u n z))
  (readBoundary : ∀ (l r : ℕ) (v : V ⊗[k] V),
    π₂ l r (((TensorProduct.map D id₀ + TensorProduct.map S D) : (V ⊗[k] V) →ₗ[k] (V ⊗[k] V)) v) =
      TensorProduct.map (u l) (LinearMap.id : G r →ₗ[k] G r) (π₂ l r v) +
        TensorProduct.map (s l) (u r) (π₂ l r v))
  (localCut : ∀ (l r : ℕ) (z : G (l+r)),
    C l r (u (l+r) z) =
      TensorProduct.map (u l) (LinearMap.id : G r →ₗ[k] G r) (C l r z) +
        TensorProduct.map (s l) (u r) (C l r z))
  (n l r : ℕ) (z : G n) :
    π₂ l r (Δ₁ (D (ι₁ n z))) =
      π₂ l r (((TensorProduct.map D id₀ + TensorProduct.map S D) : (V ⊗[k] V) →ₗ[k] (V ⊗[k] V)) (Δ₁ (ι₁ n z))) := by
  rw [onLength,readBoundary]
  simp only [deconcat_on_length]
  by_cases h : n=l+r
  · subst n
    simp only [inputCut_exact]
    exact localCut l r z
  · simp only [inputCut_other (k:=k) G C h,map_zero,zero_add]

theorem unary_coLeibniz_of_reads
  (D S : V →ₗ[k] V) (u s : ∀ n, G n →ₗ[k] G n)
  (onLength : ∀ (n : ℕ) (z : G n), D (ι₁ n z) = ι₁ n (u n z))
  (readBoundary : ∀ (l r : ℕ) (v : V ⊗[k] V),
    π₂ l r (((TensorProduct.map D id₀ + TensorProduct.map S D) : (V ⊗[k] V) →ₗ[k] (V ⊗[k] V)) v) =
      TensorProduct.map (u l) (LinearMap.id : G r →ₗ[k] G r) (π₂ l r v) +
        TensorProduct.map (s l) (u r) (π₂ l r v))
  (localCut : ∀ (l r : ℕ) (z : G (l+r)),
    C l r (u (l+r) z) =
      TensorProduct.map (u l) (LinearMap.id : G r →ₗ[k] G r) (C l r z) +
        TensorProduct.map (s l) (u r) (C l r z))
  :
    (Δ₁).comp D = ((TensorProduct.map D id₀ + TensorProduct.map S D) : (V ⊗[k] V) →ₗ[k] (V ⊗[k] V)).comp Δ₁ := by
  apply DirectSum.linearMap_ext
  intro n
  apply LinearMap.ext
  intro z
  apply pairProjection_ext (k:=k) G
  intro l r
  exact unary_cut_of_reads G C D S u s onLength readBoundary localCut n l r z

#print axioms unary_cut_of_reads
#print axioms unary_coLeibniz_of_reads
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant.SumLength.IndexedTensor
