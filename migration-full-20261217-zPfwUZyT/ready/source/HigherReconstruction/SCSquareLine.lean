import HigherReconstruction.SCSquare

/-!
# The algebraic quotient by the completed x² Jacobian is the formal line
-/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Jacobi.Single
open HigherReconstruction.Moser
open HigherReconstruction.Moser.AffineZariski
open HigherReconstruction.Moser.InverseLimit (AffineNullstellensatz)
open Chain Weights
open scoped Classical
variable {k J K : Type} [Field k]

variable [CharZero k]

def lineIn (k : Type) [Field k] : Line k →ₐ[k] JacRing (bare (sq k)) :=
  (πFree (bare (sq k))).comp (withY k)

theorem line_injective : Function.Injective (lineIn k) := by
  intro a b he
  have h : πFree (bare (sq k)) (withY k (a-b)) = 0 := by
    change lineIn k (a-b) = 0
    rw [map_sub,he,sub_self]
  rw [jac_ker] at h
  exact sub_eq_zero.mp ((proj_withY (a-b)).symm.trans ((sq_kernel _).mp h))

theorem line_onto : Function.Surjective (lineIn k) := by
  intro t
  obtain ⟨a,rfl⟩ := πFree_surjective (bare (sq k)) t
  refine ⟨proj k a,?_⟩
  apply Eq.symm
  apply sub_eq_zero.mp
  change πFree (bare (sq k)) a - πFree (bare (sq k)) (withY k (proj k a)) = 0
  rw [←map_sub,jac_ker]
  exact killed_by (J_closed _) x_mem a

def square_line (k : Type) [Field k] [CharZero k] :
    JacRing (bare (sq k)) ≃ₐ[k] Line k :=
  (AlgEquiv.ofBijective (lineIn k) ⟨line_injective,line_onto⟩).symm

#print axioms square_line
end HigherReconstruction.PCDual.GZ.Jacobi.Single
