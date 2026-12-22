import HigherReconstruction.GWInput
import HigherReconstruction.GWRight

/-!
# The homogeneous-presentation hypothesis relates the actual kernel to weighted projections
-/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Jacobi
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.Moser
open HigherReconstruction.CompletedPathProduct (sumCuts sumCuts_congr sumCuts_zero
  sumCuts_only_first wordDegree sumCuts_add sumCuts_mul_left sumCuts_mul_right)
open scoped TensorProduct Classical
universe u
variable {k J : Type u} [Field k]

namespace Weights
open Chain
variable {w : J → ℕ}

variable {A B : Type u} [Ring A] [Algebra k A] [Ring B] [Algebra k B]

variable [Fintype J]

/-- The only grading fact needed: degree projections on the algebra commute
with evaluation of power series. No hypothesis on the resulting Jacobian. -/
def DegreeCompatible (w : J → ℕ) (q : MinPres k J A) : Prop :=
  ∀ d, ∃ p : A →ₗ[k] A, ∀ x : Free k J,
    q.ρ (rectify k J (piece w d (asFormal x).val)) = p (q.ρ x)

omit [Fintype J] in
theorem piece_valid (w : J → ℕ) (d : ℕ) {P : Series k J} (hp : Valid P) :
    Valid (piece w d P) :=
  scaled_valid w (fun m => if m=d then 1 else 0) hp

theorem kernel_homogeneous (q : MinPres k J A) (h : DegreeCompatible w q) :
    Homogeneous w (kernel q) := by
  rintro _ ⟨x,hx,rfl⟩ d
  obtain ⟨p,hp⟩ := h d
  change q.ρ x = 0 at hx
  let P := piece w d (asFormal x).val
  have hv : Valid P := piece_valid _ _ (asFormal x).property
  refine ⟨rectify k J P,?_,?_⟩
  · change q.ρ (rectify k J (piece w d (asFormal x).val)) = 0
    rw [hp,hx,map_zero]
  · exact pack_read hv

theorem ideal_of_homogeneous (q : MinPres k J A) (h : DegreeCompatible w q)
    {x : Free k J} (e : jac (order J) (asFormal x).val = kernel q) :
    Homogeneous w (jac (order J) (asFormal x).val) := e.symm ▸ kernel_homogeneous q h

#print axioms kernel_homogeneous
#print axioms ideal_of_homogeneous
end Weights
end HigherReconstruction.PCDual.GZ.Jacobi
