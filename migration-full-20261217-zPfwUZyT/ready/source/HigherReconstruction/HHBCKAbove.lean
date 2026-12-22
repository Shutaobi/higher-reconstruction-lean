import HigherReconstruction.HHBCKEquation
import HigherReconstruction.HHPrimitiveAllExt

/-! The literal Ext cutoff in the localization is equivalent to the
intrinsic abelian condition used by the Postnikov induction. -/
noncomputable section
namespace HigherReconstruction.HHPrimitive.Intrinsic
open HHBarMap HHArityCone CategoryTheory
universe u
variable {k R Q Q' J J' : Type u} [Field k] [Ring R] [Algebra k R]
  [Ring Q] [Algebra k Q] [Ring Q'] [Algebra k Q']
  {U : Model k J R} {U' : Model k J' R}
  (P : DGSide U Q) (P' : DGSide U' Q')

def LocalizedAbove (d : ℤ) : Prop :=
  ∀ (S T : Type u) [AddCommGroup S] [Module k S] [Module Rᵐᵒᵖ S]
    [IsScalarTower k Rᵐᵒᵖ S] [IsSimpleModule Rᵐᵒᵖ S]
    [AddCommGroup T] [Module k T] [Module Rᵐᵒᵖ T] [IsScalarTower k Rᵐᵒᵖ T]
    [IsSimpleModule Rᵐᵒᵖ T], ∀ i, d < i → Subsingleton (LiteralK.Ext P (rightAct k R S) (rightAct k R T) i)


theorem localizedAbove_iff (d : ℤ) : LocalizedAbove P d ↔ Above P d := by
  constructor
  · intro h S T _ _ _ _ _ _ _ _ _ _ i hi
    let e := LiteralK.fromNormal P (rightAct k R S) (rightAct k R T) i
    exact ⟨fun x y => e.injective ((h S T i hi).elim _ _)⟩
  · intro h S T _ _ _ _ _ _ _ _ _ _ i hi
    let e := LiteralK.fromNormal P (rightAct k R S) (rightAct k R T) i
    exact ⟨fun x y => e.symm.injective ((h S T i hi).elim _ _)⟩

#print axioms localizedAbove_iff
end HigherReconstruction.HHPrimitive.Intrinsic
end
