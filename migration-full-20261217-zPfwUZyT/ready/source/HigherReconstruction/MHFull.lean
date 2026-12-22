import HigherReconstruction.MHLabel

/-!
# The exact ordinary zigzag induces a COS zigzag over the same H⁰ map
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
universe u
variable {k : Type u} [Field k] {S T U : DG k}

open Joint HAdjoin
variable {R B : Type u} [Ring R] [Ring B] [Algebra k R] [Algebra k B]
  (X : HAdjoin.Data k R) (Y : HAdjoin.Data k B)

set_option maxHeartbeats 1700000
set_option maxRecDepth 12000

variable (p : DG.Zigzag (Source.dg X) (Source.dg Y))

def induced : X.words.fragment.H0 ≃ₐ[k] Y.words.fragment.H0 :=
  ((label X).symm.trans (Coh.along p)).trans (label Y)

def fullPath : COS.Zigzag (full X) (full Y) :=
  (((COS.Zigzag.nil (full X)).bwd (anchor X)).concat (path p)).fwd (anchor Y)

theorem fullPath_comm (z : COS.H (full X) 0) :
    fullH0 Y ((fullPath X Y p).equiv 0 z) = induced X Y p (fullH0 X z) := by
  obtain ⟨u,rfl⟩ := ((anchor X).equiv 0).surjective z
  obtain ⟨v,rfl⟩ := (coho (Source.dg X) 0).surjective u
  rw [fullPath,COS.Zigzag.equiv_fwd,COS.Zigzag.concat_equiv,COS.Zigzag.equiv_bwd,
    COS.Zigzag.equiv_nil]
  simp only [LinearEquiv.trans_apply,LinearEquiv.refl_apply,LinearEquiv.symm_apply_apply,
    path_zero]
  change label Y (Coh.along p v) = label Y (Coh.along p ((label X).symm (label X v)))
  rw [AlgEquiv.symm_apply_apply]

theorem over : fullOver X Y (induced X Y p) :=
  ⟨fullPath X Y p,fullPath_comm X Y p⟩

theorem over_if (φ : X.words.fragment.H0 ≃ₐ[k] Y.words.fragment.H0)
    (he : ∀ x, label Y (Coh.along p x) = φ (label X x)) : fullOver X Y φ := by
  suffices h : induced X Y p = φ from h ▸ over X Y p
  apply AlgEquiv.ext
  intro a
  obtain ⟨x,rfl⟩ := (label X).surjective a
  change label Y (Coh.along p ((label X).symm (label X x))) = _
  rw [AlgEquiv.symm_apply_apply,he]

#print axioms fullPath_comm
#print axioms over
#print axioms over_if
end HigherReconstruction.PCDual.Handoff
