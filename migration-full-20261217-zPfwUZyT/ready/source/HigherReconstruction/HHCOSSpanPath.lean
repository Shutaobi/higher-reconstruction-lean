import HigherReconstruction.HHCOSSpan
import HigherReconstruction.HHCOSPath

/-! # A strict span is a path, retaining its cohomology map in every degree -/
noncomputable section
namespace HigherReconstruction.HHPrimitive.COS
open HigherReconstruction.HHBarMap
universe u
variable {k R S Q Q' I J : Type u} [Field k]
  [Ring R] [Ring S] [Algebra k R] [Algebra k S]
  [Ring Q] [Ring Q'] [Algebra k Q] [Algebra k Q']
  {U : Model k I R} {V : Model k J S}
  {P : DGSide U Q} {P' : DGSide V Q'} {φ : R ≃ₐ[k] S}

/-- A path *over this isomorphism*, not just an unlabelled zigzag. -/
def Over (φ : R ≃ₐ[k] S) (P : DGSide U Q) (P' : DGSide V Q') : Prop :=
  ∃ p : Zigzag (side P) (side P'), ∀ h, project P' (p.equiv 0 h) = φ (project P h)

namespace Span
variable (X : Span φ P P')

def zigzag : Zigzag (side P) (side P') :=
  ((Zigzag.nil (side P)).bwd (Y:=side P) (Z:=X.middle) ⟨X.left,X.qleft⟩).fwd ⟨X.right,X.qright⟩

theorem zigzag_left (i : ℤ) (z : H X.middle i) :
    X.zigzag.equiv i (X.left.onH i z) = X.right.onH i z := by
  let l : Edge X.middle (side P) := ⟨X.left,X.qleft⟩
  let r : Edge X.middle (side P') := ⟨X.right,X.qright⟩
  rw [zigzag,Zigzag.equiv_fwd,Zigzag.equiv_bwd,Zigzag.equiv_nil]
  change r.equiv i ((l.equiv i).symm (l.equiv i z)) = r.equiv i z
  rw [LinearEquiv.symm_apply_apply]

theorem zigzag_commutes (h : H (side P) 0) :
    project P' (X.zigzag.equiv 0 h) = φ (project P h) := by
  obtain ⟨z,rfl⟩ := (X.qleft 0).2 h
  rw [X.zigzag_left]
  exact X.commutes z

include X in
theorem over : Over φ P P' := ⟨X.zigzag, X.zigzag_commutes⟩

#print axioms zigzag_left
#print axioms zigzag_commutes
end Span
end HigherReconstruction.HHPrimitive.COS

