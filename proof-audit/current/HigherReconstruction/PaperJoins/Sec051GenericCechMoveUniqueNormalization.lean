import HigherReconstruction.PaperJoins.Sec051GenericCechSideChangeOfSandwich

set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
universe u

/-- The physical source and the label of a normalization do not change when a
dual is transported. No ring structure on labels, W, or a Čech type is used. -/
theorem moveUniqueCechNormalization51
    {k A H X Y L : Type u} [Field k] [AddCommGroup H] [Module k H]
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    (j : X ≃ₗ[k] Y)
    (actL : A → H → H) (actR : H → A → H)
    (leftX : A → X → X) (rightX : A → X → X)
    (leftY : A → Y → Y) (rightY : A → Y → Y)
    (read : L → H → X)
    (jl : ∀ a x, j (leftX a x) = leftY a (j x))
    (jr : ∀ a x, j (rightX a x) = rightY a (j x))
    (old : ∀ e : H ≃ₗ[k] X,
      (∀ a z, e (actL a z) = leftX a (e z)) →
      (∀ z a, e (actR z a) = rightX a (e z)) →
      ∃! c : L, ∀ z : H, e z = read c z) :
    ∀ e : H ≃ₗ[k] Y,
      (∀ a z, e (actL a z) = leftY a (e z)) →
      (∀ z a, e (actR z a) = rightY a (e z)) →
      ∃! c : L, ∀ z : H, e z = j (read c z) := by
  intro e el er
  have pull (a : X → X) (b : Y → Y) (h : ∀ x, j (a x) = b (j x)) (y : Y) :
      j.symm (b y) = a (j.symm y) :=
    j.injective (((j.apply_symm_apply _).trans (congrArg b (j.apply_symm_apply y).symm)).trans
      (h (j.symm y)).symm)
  obtain ⟨c,hc,hu⟩ := old (e.trans j.symm)
    (fun a z => (congrArg j.symm (el a z)).trans (pull _ _ (jl a) _))
    (fun z a => (congrArg j.symm (er z a)).trans (pull _ _ (jr a) _))
  refine ⟨c,fun z => (j.apply_symm_apply (e z)).symm.trans (congrArg j (hc z)),?_⟩
  intro b hb
  exact hu b (fun z => (congrArg j.symm (hb z)).trans (j.symm_apply_apply _))

#print axioms moveUniqueCechNormalization51
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
end