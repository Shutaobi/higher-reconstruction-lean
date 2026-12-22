import HigherReconstruction.NBMin

/-!
# The homogeneous algebra returns an actual conjugated H⁰ label on both the full and first dg stages
-/
noncomputable section
namespace HigherReconstruction.PCDual.Handoff
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.HHPrimitive
open HigherReconstruction.PeifferBar
open HigherReconstruction.PeifferBar.Adjoined
open HigherReconstruction.HHBarMap.DGSide
open Ordinary GZ.Jacobi
open scoped Classical
variable {k : Type} [Field k] {S T U : DG k}

open Joint HAdjoin
variable {R B : Type} [Ring R] [Ring B] [Algebra k R] [Algebra k B]
  (X : HAdjoin.Data k R) (Y : HAdjoin.Data k B)

set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

theorem cut (φ : X.words.fragment.H0 ≃ₐ[k] Y.words.fragment.H0)
    (h : fullOver X Y φ) : windowOver X Y φ := by
  obtain ⟨f,h₀⟩ := h
  refine ⟨f.window (-1),?_⟩
  intro z
  obtain ⟨x,rfl⟩ := ((full X).windowEquiv (by decide : (-1:ℤ) ≤ 0) le_rfl).surjective z
  rw [f.window_natural,fullH0_natural,fullH0_natural,h₀]

open Weights
open HigherReconstruction.Moser.AffineZariski
open HigherReconstruction.Moser.InverseLimit (AffineNullstellensatz)

variable [CharZero k] {A L : Type} [Ring A] [Algebra k A] [Fintype L]

theorem homogeneous_data
    (α : X.words.fragment.H0 ≃ₐ[k] A) (β : Y.words.fragment.H0 ≃ₐ[k] A)
    (q : MinPres k L A) {w : L → ℕ} (hw : ∀ a, 0 < w a)
    (h : Homogeneous w (Chain.kernel q))
    (ch : ChevalleyOpen k) (nul : AffineNullstellensatz k)
    (p : Extension.Model (Source.dg X)) (r : Extension.Model (Source.dg Y)) :
    ∃ (z : DG.Zigzag (Source.dg X) (Source.dg Y)) (σ : A ≃ₐ[k] A),
      induced X Y z = (α.trans σ).trans β.symm ∧
      fullOver X Y ((α.trans σ).trans β.symm) ∧
      windowOver X Y ((α.trans σ).trans β.symm) := by
  obtain ⟨z⟩ := Extension.compare_algebraic q hw h ch nul p r ((label X).trans α) ((label Y).trans β)
  obtain ⟨σ,hσ⟩ := automorphism X Y α β z
  have eq : induced X Y z = (α.trans σ).trans β.symm := by
    apply AlgEquiv.ext
    intro x
    obtain ⟨a,rfl⟩ := (label X).surjective x
    rw [induced_label,AlgEquiv.trans_apply,AlgEquiv.trans_apply,hσ,AlgEquiv.symm_apply_apply]
  exact ⟨z,σ,eq,eq ▸ over X Y z,eq ▸ cut X Y _ (over X Y z)⟩

#print axioms cut
#print axioms homogeneous_data
end HigherReconstruction.PCDual.Handoff
