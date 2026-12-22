import HigherReconstruction.PeifferOrdStep

/-! # Correcting a cochain on the shifted tail
For a homogeneous cycle f of degree p on F ⊕ D[1], with δ g = f|F,
the unshifted tail cycle is f|D + (−1)^(p−1) g i ε. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.NCCR.Ord
open HHPrimitive COS HHBarMap MulOpposite
open BarTriangular BarDesuspension BarCoderivation
universe u
variable {k Λ I X Y : Type u} [Field k] [Ring Λ] [Algebra k Λ]
  {M : Model k I Λ} {P : DGSide M Λ}
  [AddCommGroup X] [Module k X] [Module Λᵐᵒᵖ X] [IsScalarTower k Λᵐᵒᵖ X]
  [AddCommGroup Y] [Module k Y]

variable {F : Type u} [AddCommGroup F] [Module k F] [Module Λᵐᵒᵖ F] [IsScalarTower k Λᵐᵒᵖ F]
  (i : X →ₗ[Λᵐᵒᵖ] F) (D : Resolution P (rightAct k Λ X))

variable {W : Target P Y} {p : ℤ} (f : (F × D.X) →ₗ[k] Y) (g : F →ₗ[k] Y)

def correction (p : ℤ) : D.X →ₗ[k] Y :=
  f.comp (LinearMap.inr k F D.X) + koszulSign k (p-1) •
    (g.comp ((i.restrictScalars k).comp D.ε))

theorem correct_apply (z : D.X) :
    correction i D f g p z = f (0,z) + koszulSign k (p-1) • g (i (D.ε z)) := rfl

omit [Module Λᵐᵒᵖ F] [IsScalarTower k Λᵐᵒᵖ F] in
theorem decompose (x : F) (z : D.X) :
    f (x,z) = f (x,0) + f (0,z) := by
  rw [← map_add]
  simp

theorem graded_correction (hf : (prepend i D).GrMap W p f)
    (hg : (single P F).GrMap W (p-1) g) :
    D.dg.GrMap W (p-1) (correction i D f g p) := by
  constructor
  · intro z b
    have e := hf.1 (0,z) b
    rw [act_pair,map_zero] at e
    rw [correct_apply,correct_apply,e,headLin,hg.1,map_add,map_smul]
  · intro j z hz
    have h : (0,z) ∈ (prepend i D).weight (j-1) := by
      rw [grade_pair,sub_add_cancel]
      exact ⟨Submodule.zero_mem _,hz⟩
    have e := hf.2 (j-1) (0,z) h
    rw [show j-1+p=j+(p-1) by omega] at e
    rw [correct_apply]
    exact Submodule.add_mem _ e
      (Submodule.smul_mem _ _ (hg.2 j _ (headGrade i D hz)))

theorem sign_step (k : Type u) [Field k] (p : ℤ) :
    koszulSign k p = -koszulSign k (p-1) := by
  rw [neg_sign,sub_add_cancel]

theorem cycle_correction
    (hf : ∀ x, W.δ (f x) = koszulSign k p • f ((prepend i D).δ x))
    (hg : ∀ x, W.δ (g x) = f (x,0)) (z : D.X) :
    W.δ (correction i D f g p z) = koszulSign k (p-1) • correction i D f g p (D.dg.δ z) := by
  rw [correct_apply,map_add,map_smul,hf,δ_pair,hg,correct_apply,D.chain,map_zero,map_zero,
    smul_zero,add_zero,sign_step k p,neg_smul,decompose D f]
  have e : f (0,-D.dg.δ z) = -f (0,D.dg.δ z) := by
    have a : ((0:F),-D.dg.δ z) = -((0:F),D.dg.δ z) := by
      apply Prod.ext
      · exact neg_zero.symm
      · rfl
    exact (congrArg f a).trans (map_neg f _)
  rw [e,smul_add,smul_neg]
  abel

#print axioms graded_correction
#print axioms cycle_correction
end HigherReconstruction.PeifferBar.NCCR.Ord

