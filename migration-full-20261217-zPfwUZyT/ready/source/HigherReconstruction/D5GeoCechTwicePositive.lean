import HigherReconstruction.HAFlat
import HigherReconstruction.D5GeoCechPositiveCut

/-! On the literal twice-pulled-back row, cut and read the actual first
positive cohomology. No second positive exactness input. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time
open scoped TensorProduct
universe u
variable {B O D R Λ E X Y Z : Type u}
  [CommRing B] [CommRing O] [CommRing D] [CommRing R]
  [Algebra B O] [Algebra O D] [Algebra D R] [Module.Flat D R]
  [Ring Λ] [Ring E] [Algebra B Λ] [Algebra B E]
  {N : ℕ → Type u} [∀ n, AddCommGroup (N n)] [∀ n, Module B (N n)]
  [Algebra D (O ⊗[B] Λ)] [Algebra D (O ⊗[B] E)]
  [∀ n, Module D (O ⊗[B] N n)] [∀ n, IsScalarTower O D (O ⊗[B] N n)]
  [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z]
  {i : Λ →ₐ[B] E} {d₀ : E →ₗ[B] N 0} {d : ∀ n, N n →ₗ[B] N (n+1)}
  {j : (O ⊗[B] Λ) →ₐ[D] (O ⊗[B] E)}
  {g₀ : (O ⊗[B] E) →ₗ[D] (O ⊗[B] N 0)}
  {g : ∀ n, (O ⊗[B] N n) →ₗ[D] (O ⊗[B] N (n+1))}
local notation "P" => (R ⊗[D] (O ⊗[B] E))
local notation "Q" => (R ⊗[D] (O ⊗[B] N 0))
local notation "L" => (R ⊗[D] (O ⊗[B] N 1))

theorem twice_positive (t : O) (t' : R)
    (ht : algebraMap D R (algebraMap O D t) = t')
    (reg : Function.Injective (t * ·))
    (a : Augmented i.toLinearMap d₀ d) (b : Bounded N)
    (flat : ∀ n, Module.Flat B (N n))
    (compat : Compatible O i d₀ d j g₀ g)
    (e₀ : Mod t' P ≃ₗ[R] X) (e₁ : Mod t' Q ≃ₗ[R] Y) (e₂ : Mod t' L ≃ₗ[R] Z)
    (d' : X →ₗ[R] Y) (g' : Y →ₗ[R] Z)
    (h₀ : ∀ x, e₁ (cut t' (g₀.baseChange R) x) = d' (e₀ x))
    (h₁ : ∀ x, e₂ (cut t' ((g 0).baseChange R) x) = g' (e₁ x))
    (x : LinearMap.ker g') : ∃ y, d' y = x.val := by
  letI := flat 2
  have regular : Regular t' (R ⊗[D] (O ⊗[B] N 2)) := by
    rw [← ht]
    apply completed
    intro v w eq
    apply extended (B:=B) (A:=N 2) t reg
    change t • v = t • w
    rw [← IsScalarTower.algebraMap_smul D t v, ← IsScalarTower.algebraMap_smul D t w]
    exact eq
  have C := Cech.twice O a b flat compat R
  have h01 : Function.Exact (g₀.baseChange R) ((g 0).baseChange R) := C.1.one
  have h12 : Function.Exact ((g 0).baseChange R) ((g 1).baseChange R) := C.1.higher 0
  exact positive_cycle_boundary ((g 1).baseChange R) e₀ e₁ e₂ d' g' h₀ h₁ h01 h12 regular x

#print axioms twice_positive
end HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time
