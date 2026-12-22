import HigherReconstruction.D5GeoOrbitSubmodule
/-! Independence already holds at the two-term stage: neither the
comparison of the coefficient module nor the Peiffer lifts change the
submodule for a fixed marking. No threefold bound is used. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace First
open HHPrimitive PeifferBar PeifferBar.Adjoined PeifferLinear PeifferBridge TwoTerm
open ResidueDual Series FixedPhi.Ordinary IsLocalRing
attribute [local instance] Series.isLocal Series.isNoetherian
universe u
variable {k : Type u} [Field k] {Λ Γ A : Type u} [Ring Λ] [Ring Γ] [Ring A]
  [Algebra k Λ] [Algebra k Γ] [Algebra k A]
  (W : HAdjoin.Data k Λ)
  (Z : HAdjoin.Data k Γ)
  [Nontrivial W.words.fragment.H0] [Nontrivial Z.words.fragment.H0]
  (F : Pack k W.words.fragment.H0) (G : Pack k Z.words.fragment.H0)
  {P : ResidueDual.Chart k F.R} {Q : ResidueDual.Chart k G.R}
  {s : (balanced W).Choice} {r : (balanced Z).Choice}
  (p : ResidueDual.Chart.Duality F.chart P (Kernel.actions s))
  (q : ResidueDual.Chart.Duality G.chart Q (Kernel.actions r))
  (u₁ : (balanced W).Choice) (u₂ : (balanced Z).Choice)
  (D : Pack k A) (α : W.words.fragment.H0 ≃ₐ[k] A)
  (δ : Z.words.fragment.H0 ≃ₐ[k] A)
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 7500



theorem kernel_window (β : A ≃ₐ[k] A) :
    move D β (line W F p u₁ D α) = line Z G q u₂ D δ ↔
      windowOver W Z ((α.trans β).trans δ.symm) :=
  (move_line W Z F G p q u₁ u₂ D α δ β).trans
    ((transport W Z F G p q u₁ u₂ D α δ β).trans
      (first_pack W Z _ F G p q u₁ u₂).symm)

theorem unique_line (G' : Pack k W.words.fragment.H0)
    {Q' : ResidueDual.Chart k G'.R} {r' : (balanced W).Choice}
    (q' : ResidueDual.Chart.Duality G'.chart Q' (Kernel.actions r'))
    (u₂' : (balanced W).Choice) :
    line W F p u₁ D α = line W G' q' u₂' D α := by
  letI := action D
  have h : windowOver W W ((α.trans (AlgEquiv.refl : A ≃ₐ[k] A)).trans α.symm) := by
    refine ⟨.nil _,fun v => ?_⟩
    rw [COS.Zigzag.equiv_nil]
    exact (α.symm_apply_apply _).symm
  exact (one_smul (A ≃ₐ[k] A) (line W F p u₁ D α)).symm.trans
    ((kernel_window W W F G' p q' u₁ u₂' D α α AlgEquiv.refl).mpr h)

omit [Nontrivial W.words.fragment.H0] [Nontrivial Z.words.fragment.H0] in
theorem matched (β : A ≃ₐ[k] A) :
    fullOver W Z ((α.trans β).trans δ.symm) ↔
    ∃ z : COS.Zigzag (full W) (full Z),
      ∀ v, δ (fullH0 Z (z.equiv 0 v)) = β (α (fullH0 W v)) := by
  constructor
  · rintro ⟨z,h⟩
    refine ⟨z,fun v => ?_⟩
    rw [h]
    exact δ.apply_symm_apply _
  · rintro ⟨z,h⟩
    refine ⟨z,fun v => δ.injective ?_⟩
    rw [h]
    exact (δ.apply_symm_apply _).symm

end First
end HigherReconstruction.D5Contact.Formal.Geometry
