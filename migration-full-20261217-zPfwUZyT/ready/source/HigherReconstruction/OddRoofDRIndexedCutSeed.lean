import HigherReconstruction.OddRoofDRIndexedTensorRead

/-! Isolated explicit telescope for a cut at a matching length. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant.SumLength.IndexedTensor
open scoped TensorProduct

def inputCutSeed (k : Type) [CommSemiring k] (G : ℕ → Type)
    [∀ i, AddCommMonoid (G i)] [∀ i, Module k (G i)]
    (C : ∀ l r : ℕ, G (l+r) →ₗ[k] (G l ⊗[k] G r)) (n l r : ℕ) :
    G n →ₗ[k] (G l ⊗[k] G r) :=
  if h : n = l+r then by
    subst n
    exact C l r
  else 0

theorem inputCutSeed_same (k : Type) [CommSemiring k] (G : ℕ → Type)
    [∀ i, AddCommMonoid (G i)] [∀ i, Module k (G i)]
    (C : ∀ l r : ℕ, G (l+r) →ₗ[k] (G l ⊗[k] G r)) (l r : ℕ) :
    inputCutSeed k G C (l+r) l r = C l r := by
  simp [inputCutSeed]

theorem inputCutSeed_other (k : Type) [CommSemiring k] (G : ℕ → Type)
    [∀ i, AddCommMonoid (G i)] [∀ i, Module k (G i)]
    (C : ∀ l r : ℕ, G (l+r) →ₗ[k] (G l ⊗[k] G r))
    {n l r : ℕ} (h : n ≠ l+r) :
    inputCutSeed k G C n l r = 0 := by
  simp [inputCutSeed,h]

#print axioms inputCutSeed_same
#print axioms inputCutSeed_other
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant.SumLength.IndexedTensor

