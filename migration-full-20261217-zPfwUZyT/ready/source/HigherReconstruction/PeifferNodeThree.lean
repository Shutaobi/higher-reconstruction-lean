import HigherReconstruction.PeifferNodeSeriesData

/-! # The node gives finite negative cohomology and the d=3 matrix
The computation concerns H^-1 of the untruncated h-adjoined algebra.
The NCCR, BCL and Booth inputs are stated independently. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined
open HHPrimitive HHBarMap HHBarMap.DGSide COS Periodic
open PeifferLinear PeifferBridge TwoTerm
open ResidueDual IsLocalRing
universe u
variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
  (W : HAdjoin.Data k Λ) [Nontrivial W.words.fragment.H0]
  (c : Node.Computation W.words)
set_option maxHeartbeats 900000

private theorem finiteRegular {A X Y : Type u} [Ring A] [Algebra k A]
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y] [Module A Y]
    {b : FixedPhi.Actions k k A X}
    (θ : A ≃ₐ[k] O k) (t : X ≃ₗ[k] O k) (e : X ≃ₗ[k] Y)
    (left : ∀ a x, e (b.left a x) = a • e x)
    (eval_left : ∀ a x, t (b.left a x) = θ a * t x) : Module.Finite A Y := by
  let f := t.symm.trans e
  refine finite_of_cover θ.symm.toAlgHom.toRingHom f.toLinearMap.toAddMonoidHom f.surjective ?_
  intro o x
  obtain ⟨z,rfl⟩ := t.surjective x
  change e (t.symm (o * t z)) = θ.symm o • e (t.symm (t z))
  rw [LinearEquiv.symm_apply_apply, ← left]
  congr 1
  apply t.injective
  rw [LinearEquiv.apply_symm_apply,eval_left,θ.apply_symm_apply]

include c in
theorem node_minus (h : HHSemi.Presents (presentation W)) :
    Module.Finite W.words.fragment.H0 (h.Graded (-1)) := by
  letI := h.leftModule (-1)
  let s := c.exists_sections.some
  exact finiteRegular (b:=Kernel.actions s) c.even c.odd (beta W)
    (beta_left W h s) (node_left W c s)

variable (T : Type u) [CommRing T] [Algebra k T] [Algebra T Λ] [IsScalarTower k T Λ]
  [IsLocalRing T] [Nontrivial Λ] [Module.Finite T Λ]

def nodeThree (i : Inputs W T)
    (roots : Block.RootCondition k)
    (residue : Function.Surjective (algebraMap k (T ⧸ maximalIdeal T))) :
    ThreeData (presentation W) := by
  haveI : Module.Finite T W.words.fragment.H0 := Module.Finite.of_surjective
    (Ideal.Quotient.mkₐ T W.words.fragment.boundaries).toLinearMap
    (Ideal.Quotient.mkₐ_surjective T W.words.fragment.boundaries)
  exact i.transfer.build T residue W.words.fragment.q W.words.fragment.q_surjective roots
    i.bcl i.dimension (NCCR.right_cy T k Λ i.E i.hull residue i.iw)
    (compare W i.booth) i.period (node_minus W c i.transfer.pres)

#print axioms node_minus
#print axioms nodeThree
end HigherReconstruction.PeifferBar.Adjoined

