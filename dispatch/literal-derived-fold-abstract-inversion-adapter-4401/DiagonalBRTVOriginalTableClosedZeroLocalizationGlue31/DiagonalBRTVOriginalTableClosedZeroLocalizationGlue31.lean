import HigherReconstruction.DiagonalBRTVOriginalTableClosedZeroCategoryGlue31
import HigherReconstruction.DiagonalBRTVOriginalTableClosedZeroClassIsIso31
import Mathlib.CategoryTheory.Localization.Construction

/-! Consume the checked actual class isomorphism in a formal
IsInvertedBy adapter *before* substituting the native models. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open CategoryTheory
open DiagonalClasses (onCycles)
universe u v w a b z
variable {k : Type u} [Field k] {S : Type w} {T : Type a}
variable {C : Type b} [CategoryTheory.Category.{z} C]
variable (L : Table.{u,v,w} k S) (M : Table.{u,v,a} k T)

theorem originalStrictClosedZero_inverts31 (W : MorphismProperty C)
    (obj : C → S) (Z : ∀ {X Y : C}, (X ⟶ Y) → L.ZMap (obj X) (obj Y) 0)
    (one : ∀ X, Z (𝟙 X) = ⟨L.id (obj X),L.closed (obj X)⟩)
    (mul : ∀ {X Y Z' : C} (f : X ⟶ Y) (g : Y ⟶ Z'),
      Z (f≫g) = L.zcomp (zero_add (0:ℤ)) (Z g) (Z f))
    (E : ClosedHZeroReadback31 L M)
    (invEach : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), W f →
      M.Invertible (degreeZero (onCycles (E.chain (obj X) (obj Y)) 0 (Z f)))) :
    W.IsInvertedBy (originalFunctor_of_strictClosedZero31 L obj (@Z) one (@mul) ⋙ closedHZeroReadbackFunctor31 E) :=
  fun _ _ f hf => closedHZeroReadbackFunctor_classIsIso31 L M E (Z f) (invEach f hf)

#print axioms originalStrictClosedZero_inverts31
end HigherReconstruction.PointRecovery.Morita.Table
end
