import HigherReconstruction.HHCOSFirstOver
import HigherReconstruction.HHCOSRelabel

/-!
# Transport D13 along an actual labelled presentation edge
No choice of isomorphism on cohomology is used apart from a map computed from the edge.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive.COS
open HigherReconstruction.HHBarMap
universe u
variable {k R S Q Q' J J' : Type u} [Field k]
  [Ring R] [Algebra k R] [Ring S] [Algebra k S]
  [Ring Q] [Algebra k Q] [Ring Q'] [Algebra k Q']
  {U : Model k J R} {U' : Model k J' S}
  {P : DGSide U Q} {P' : DGSide U' Q'} {X Y : AlgebraDG k}


structure Tagged (P : DGSide U Q) {X : AlgebraDG k} (label : H X 0 → R) where
  edge : Edge (side P) X
  atZero : ∀ z, label (edge.equiv 0 z) = project P z

namespace Tagged

def firstZero (P : DGSide U Q) (z : H ((side P).window (-1)) 0) : R :=
  project P (((side P).windowEquiv (by decide : (-1:ℤ) ≤ 0) le_rfl).symm z)

theorem firstZero_endpoint (P : DGSide U Q) (z : H ((side P).window (-1)) 0) :
    projectTrunc P (by decide : (-1:ℤ) ≤ 0) ((endpoint P (-1)).equiv 0 z) =
      firstZero P z := by
  obtain ⟨x,rfl⟩ := ((side P).windowEquiv (by decide : (-1:ℤ) ≤ 0) le_rfl).surjective z
  rw [endpoint_natural,projectTrunc_cut,firstZero,LinearEquiv.symm_apply_apply]

variable {label : H X 0 → R} {label' : H Y 0 → S}
  (p : Tagged (X:=X) P label) (p' : Tagged (X:=Y) P' label')
  (φ : R ≃ₐ[k] S)

include p p' in
theorem over :
    Over φ P P' ↔
      ∃ a : Zigzag X Y, ∀ z, label' (a.equiv 0 z) = φ (label z) :=
  change_zero p.edge p'.edge (r:=project P) (s:=project P') (r':=label) (s':=label')
    φ AlgEquiv.refl AlgEquiv.refl p.atZero p'.atZero

variable {read : H (X.window (-1)) 0 → R} {read' : H (Y.window (-1)) 0 → S}
  (comm : ∀ z, read (X.windowEquiv (by decide : (-1:ℤ) ≤ 0) le_rfl z) = label z)
  (comm' : ∀ z, read' (Y.windowEquiv (by decide : (-1:ℤ) ≤ 0) le_rfl z) = label' z)

include comm in
theorem firstZero_square (z : H ((side P).window (-1)) 0) :
    read ((p.edge.window (-1)).equiv 0 z) = firstZero P z := by
  obtain ⟨x,rfl⟩ := ((side P).windowEquiv (by decide : (-1:ℤ) ≤ 0) le_rfl).surjective z
  rw [Edge.window_natural,comm,p.atZero,firstZero,LinearEquiv.symm_apply_apply]

include p p' comm comm' in
theorem cut :
    CutOver φ P P' (by decide : (-1:ℤ) ≤ 0) ↔
      ∃ a : Zigzag (X.window (-1)) (Y.window (-1)), ∀ z, read' (a.equiv 0 z) = φ (read z) :=
  (change_zero (endpoint P (-1)) (endpoint P' (-1)) (r:=firstZero P) (s:=firstZero P')
    (r':=projectTrunc P (by decide : (-1:ℤ) ≤ 0))
    (s':=projectTrunc P' (by decide : (-1:ℤ) ≤ 0))
    φ AlgEquiv.refl AlgEquiv.refl (firstZero_endpoint P) (firstZero_endpoint P')).symm.trans
    (change_zero (p.edge.window (-1)) (p'.edge.window (-1))
      (r:=firstZero P) (s:=firstZero P') (r':=read) (s':=read')
      φ AlgEquiv.refl AlgEquiv.refl (p.firstZero_square comm) (p'.firstZero_square comm'))

#print axioms over
#print axioms cut
end Tagged
end HigherReconstruction.HHPrimitive.COS

