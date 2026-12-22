import HigherReconstruction.NRPath

/-!
# A fixed COS label is equivalent to an ordinary nonpositive dg path inducing it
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

set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

variable (p : COS.Zigzag (full X) (full Y))

def unanchor : COS.Zigzag (obj (Source.dg X)) (obj (Source.dg Y)) :=
  (((COS.Zigzag.nil _).fwd (anchor X)).concat p).bwd (anchor Y)

def recover : DG.Zigzag (Source.dg X) (Source.dg Y) :=
  trim (unanchor X Y p)

theorem recover_comm (a : Coh.H (Source.dg X)) :
    label Y (Coh.along (recover X Y p) a) =
      fullH0 Y (p.equiv 0 ((anchor X).equiv 0 (coho (Source.dg X) 0 a))) := by
  rw [label_apply,Coh.along_to_linear,recover,trim_comm _ 0 le_rfl,unanchor,
    COS.Zigzag.equiv_bwd,COS.Zigzag.concat_equiv,COS.Zigzag.equiv_fwd,COS.Zigzag.equiv_nil]
  simp only [LinearEquiv.trans_apply,LinearEquiv.refl_apply,LinearEquiv.apply_symm_apply]

theorem recover_label (φ : X.words.fragment.H0 ≃ₐ[k] Y.words.fragment.H0)
    (h : ∀ z, fullH0 Y (p.equiv 0 z) = φ (fullH0 X z)) :
    induced X Y (recover X Y p) = φ := by
  apply AlgEquiv.ext
  intro x
  obtain ⟨a,rfl⟩ := (label X).surjective x
  change label Y (Coh.along (recover X Y p) ((label X).symm (label X a))) = φ (label X a)
  rw [AlgEquiv.symm_apply_apply,recover_comm,h,label_apply]

theorem ordinary_iff (φ : X.words.fragment.H0 ≃ₐ[k] Y.words.fragment.H0) :
    (∃ z : DG.Zigzag (Source.dg X) (Source.dg Y), induced X Y z = φ) ↔ fullOver X Y φ := by
  constructor
  · rintro ⟨z,rfl⟩
    exact over X Y z
  · rintro ⟨f,h⟩
    exact ⟨recover X Y f,recover_label X Y f φ h⟩

#print axioms recover_comm
#print axioms recover_label
#print axioms ordinary_iff
end HigherReconstruction.PCDual.Handoff
