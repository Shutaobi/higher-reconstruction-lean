import HigherReconstruction.HHBCKNative
import HigherReconstruction.HHRebaseDelta

/-! The literal localization at the two ends of a marked comparison.
The transported right actions are those induced by the H⁰ isomorphism.
No numerical assumption is made to transfer either predicate. -/
noncomputable section
namespace HigherReconstruction.HHPrimitive.Rebase
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarDesuspension
  HigherReconstruction.BarStageRestriction HigherReconstruction.BarNormalizedDefect
  HigherReconstruction.BarConcreteLifting HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone MulOpposite
open scoped TensorProduct

universe u
variable {k R S Q A B J : Type u} [Field k] [Ring R] [Algebra k R]
  [Ring S] [Algebra k S] [Ring Q] [Algebra k Q] (φ : R ≃ₐ[k] S)
  {M : Model k A R} {N : Model k B S} {U : Model k J S}


variable {Q₁ J₁ : Type u} [Ring Q₁] [Algebra k Q₁] {U₁ : Model k J₁ R}
  (P₁ : DGSide U₁ Q₁) (P₂ : DGSide U Q)

def NativeMatches (d : ℤ) : Prop :=
  ∀ (X Y : Type u) [AddCommGroup X] [Module k X] [Module Rᵐᵒᵖ X]
    [IsScalarTower k Rᵐᵒᵖ X] [IsSimpleModule Rᵐᵒᵖ X]
    [AddCommGroup Y] [Module k Y] [Module Rᵐᵒᵖ Y]
    [IsScalarTower k Rᵐᵒᵖ Y] [IsSimpleModule Rᵐᵒᵖ Y],
    Module.finrank k (LiteralK.Ext P₁ (rightAct k R X) (rightAct k R Y) d) =
      Module.finrank k (LiteralK.Ext P₂ (transportedAct φ X) (transportedAct φ Y) d)

open scoped Classical

def NativeDelta (d : ℤ) : Prop :=
  ∀ (X Y : Type u) [AddCommGroup X] [Module k X] [Module Rᵐᵒᵖ X]
    [IsScalarTower k Rᵐᵒᵖ X] [IsSimpleModule Rᵐᵒᵖ X]
    [AddCommGroup Y] [Module k Y] [Module Rᵐᵒᵖ Y]
    [IsScalarTower k Rᵐᵒᵖ Y] [IsSimpleModule Rᵐᵒᵖ Y],
    Module.finrank k (LiteralK.Ext P₁ (rightAct k R X) (rightAct k R Y) d) =
      if Nonempty (X ≃ₗ[Rᵐᵒᵖ] Y) then 1 else 0

theorem nativeMatches_iff (d : ℤ) :
    NativeMatches φ P₁ P₂ d ↔ Matches φ P₁ P₂ d := by
  constructor
  · intro h X Y _ _ _ _ _ _ _ _ _ _
    exact (LiteralK.nativeBarExt P₁ (rightAct k R X) (rightAct k R Y) d).finrank_eq.trans
      ((h X Y).trans
        (LiteralK.nativeBarExt P₂ (transportedAct φ X) (transportedAct φ Y) d).finrank_eq.symm)
  · intro h X Y _ _ _ _ _ _ _ _ _ _
    exact (LiteralK.nativeBarExt P₁ (rightAct k R X) (rightAct k R Y) d).finrank_eq.symm.trans
      ((h X Y).trans
        (LiteralK.nativeBarExt P₂ (transportedAct φ X) (transportedAct φ Y) d).finrank_eq)

theorem nativeDelta_iff (d : ℤ) : NativeDelta P₁ d ↔ TopDelta P₁ d := by
  constructor
  · intro h X Y _ _ _ _ _ _ _ _ _ _
    exact (LiteralK.nativeBarExt P₁ (rightAct k R X) (rightAct k R Y) d).finrank_eq.trans (h X Y)
  · intro h X Y _ _ _ _ _ _ _ _ _ _
    exact (LiteralK.nativeBarExt P₁ (rightAct k R X) (rightAct k R Y) d).finrank_eq.symm.trans (h X Y)

theorem native_matches_delta {d : ℤ} (δ : NativeDelta P₁ d) (δ' : NativeDelta P₂ d) :
    NativeMatches φ P₁ P₂ d :=
  (nativeMatches_iff φ P₁ P₂ d).mpr (matches_delta φ P₁ P₂
    ((nativeDelta_iff P₁ d).mp δ) ((nativeDelta_iff P₂ d).mp δ'))

#print axioms nativeMatches_iff
#print axioms nativeDelta_iff
#print axioms native_matches_delta
end HigherReconstruction.HHPrimitive.Rebase
