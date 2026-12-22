import HigherReconstruction.PeifferMinusIsomorphism
import HigherReconstruction.PeifferOmegaFinite

/-! # AR duality on the balanced kernel gives the required left-module finiteness -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined
open HHPrimitive HHBarMap HHBarMap.DGSide COS Periodic
open PeifferLinear PeifferBridge TwoTerm
universe u
variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
  (W : HAdjoin.Data k Λ) [Nontrivial W.words.fragment.H0]

open ResidueDual
variable {R : Type u} [Ring R] [Algebra (O k) R] [Algebra k R] [IsScalarTower k (O k) R]
  {F : Parameter k W.words.fragment.H0 R} {C : ResidueDual.Chart k R}
  {s : (balanced W).Choice} (p : ResidueDual.Chart.Duality F C (Kernel.actions s))
  (h : HHSemi.Presents (presentation W))
set_option maxHeartbeats 800000

private theorem finiteDual {A X Y : Type u} [Ring A] [Algebra k A]
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y] [Module A Y]
    {B : Parameter k A R} {b : FixedPhi.Actions k k A X}
    (d : ResidueDual.Chart.Duality B C b) (e : X ≃ₗ[k] Y)
    (left : ∀ a x, e (b.left a x) = a • e x) : Module.Finite A Y := by
  letI := B.omega_finite
  let f := d.omega.symm.trans e
  refine finite_of_cover B.g f.toLinearMap.toAddMonoidHom f.surjective ?_
  intro o x
  obtain ⟨z,rfl⟩ := d.omega.surjective x
  change e (d.omega.symm (o • d.omega z)) = B.g o • e (d.omega.symm (d.omega z))
  rw [← B.left_parameter, ← d.left,LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply,left]

include p in
theorem minus_finite : Module.Finite W.words.fragment.H0 (h.Graded (-1)) := by
  letI := h.leftModule (-1)
  exact finiteDual p (beta W) (beta_left W h s)

#print axioms minus_finite
end HigherReconstruction.PeifferBar.Adjoined

