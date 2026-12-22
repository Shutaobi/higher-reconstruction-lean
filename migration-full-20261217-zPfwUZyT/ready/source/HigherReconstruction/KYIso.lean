import HigherReconstruction.KYChain

/-!
# A one-vertex Keller–Yang theorem without choosing cycle representatives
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

namespace KY
open Chain Substitution
variable {K L : Type u} [Fintype J] [Fintype K] [Fintype L]

open Weights
variable {W : Series k J} {V : Series k K}
  (G : Gamma (bouquet J) W) (H : Gamma (bouquet K) V)
  (F : Free k J ≃ₐ[k] Free k K)

def transport : PathArray k J ≃ₗ[k] PathArray k K :=
  ((unpack k J).symm.trans (bigEquiv F).toLinearEquiv).trans (unpack k K)

theorem transport_unpack (x : Big k J) :
    transport F (unpack k J x) = unpack k K (lift F x) := by
  change unpack k K (lift F ((unpack k J).symm (unpack k J x))) = _
  rw [LinearEquiv.symm_apply_apply]

def iso (h : CyEq (F (potential G.normal)) (potential H.normal)) : Extension.Iso G H where
  E := transport F
  graded := by
    intro x i
    obtain ⟨x,rfl⟩ := (unpack k J).surjective x
    rw [transport_unpack]
    exact lift_graded G H F x i
  unit := by
    rw [←unpack_one G,transport_unpack,map_one,unpack_one H]
  product := by
    intro x y
    obtain ⟨x,rfl⟩ := (unpack k J).surjective x
    obtain ⟨y,rfl⟩ := (unpack k J).surjective y
    rw [←unpack_mul G,transport_unpack,transport_unpack,transport_unpack,map_mul,unpack_mul H]
  deriv := by
    intro x
    obtain ⟨x,rfl⟩ := (unpack k J).surjective x
    rw [←unpack_diff,transport_unpack,transport_unpack,lift_d G H F h,unpack_diff]

/-- All finite bouquets and both potentials over an arbitrary common field.
Only the supplied completed Gamma specifications are used. -/
theorem kellerYang (k : Type u) [Field k] : Extension.KellerYang k := by
  intro J K _ _ W V G H h
  obtain ⟨F,_,_,h⟩ := h
  exact ⟨iso G H F h⟩

#print axioms iso
#print axioms kellerYang
end KY
end HigherReconstruction.PCDual.GZ.Jacobi
