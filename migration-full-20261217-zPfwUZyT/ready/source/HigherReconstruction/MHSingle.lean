import HigherReconstruction.MHFull
import HigherReconstruction.SCBrown

/-!
# Listed algebras determine the h-adjoined dg object, not the choice of its labels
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

open HigherReconstruction.Moser.AffineZariski
open HigherReconstruction.Moser.InverseLimit (AffineNullstellensatz)

set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

theorem induced_label (z : DG.Zigzag (Source.dg X) (Source.dg Y))
    (x : Coh.H (Source.dg X)) :
    induced X Y z (label X x) = label Y (Coh.along z x) := by
  change label Y (Coh.along z ((label X).symm (label X x))) = _
  rw [AlgEquiv.symm_apply_apply]

theorem automorphism {L : Type} [Ring L] [Algebra k L]
    (α : X.words.fragment.H0 ≃ₐ[k] L) (β : Y.words.fragment.H0 ≃ₐ[k] L)
    (z : DG.Zigzag (Source.dg X) (Source.dg Y)) :
    ∃ σ : L ≃ₐ[k] L, ∀ x, σ (α (label X x)) = β (label Y (Coh.along z x)) := by
  refine ⟨(α.symm.trans (induced X Y z)).trans β, fun x => ?_⟩
  rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply, induced_label]

variable [CharZero k]

theorem listed_over (ch : ChevalleyOpen k) (nul : AffineNullstellensatz k)
    (listed : Single.Listed k X.words.fragment.H0)
    (p : Extension.Model (Source.dg X)) (q : Extension.Model (Source.dg Y))
    (φ : X.words.fragment.H0 ≃ₐ[k] Y.words.fragment.H0) :
    ∃ z : DG.Zigzag (Source.dg X) (Source.dg Y), fullOver X Y (induced X Y z) := by
  obtain ⟨z⟩ := Single.listed_zigzag ch nul listed p q (label X) ((label Y).trans φ.symm)
  exact ⟨z,over X Y z⟩

#print axioms induced_label
#print axioms automorphism
#print axioms listed_over
end HigherReconstruction.PCDual.Handoff
