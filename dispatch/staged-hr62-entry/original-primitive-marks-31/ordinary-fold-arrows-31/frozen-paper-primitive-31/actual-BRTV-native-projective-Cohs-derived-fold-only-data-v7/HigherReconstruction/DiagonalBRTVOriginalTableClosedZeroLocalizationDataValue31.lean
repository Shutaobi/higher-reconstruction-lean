import HigherReconstruction.DiagonalBRTVOriginalTableClosedZeroLocalizationData31

/-! Expose the constructed functor before comparing native specializations. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open CategoryTheory
open DiagonalClasses (onCycles)
universe u v w a b z
variable {k : Type u} [Field k] {S : Type w} {T : Type a}
variable {C : Type b} [CategoryTheory.Category.{z} C]
variable (L : Table.{u,v,w} k S) (M : Table.{u,v,a} k T)

theorem originalStrictClosedZero_inversionData_val31 (W : MorphismProperty C)
    (obj : C → S) (Z : ∀ {X Y : C}, (X ⟶ Y) → L.ZMap (obj X) (obj Y) 0)
    (one : ∀ X, Z (𝟙 X) = ⟨L.id (obj X),L.closed (obj X)⟩)
    (mul : ∀ {X Y Z' : C} (f : X ⟶ Y) (g : Y ⟶ Z'),
      Z (f≫g) = L.zcomp (zero_add (0:ℤ)) (Z g) (Z f))
    (E : ClosedHZeroReadback31 L M)
    (invEach : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), W f →
      M.Invertible (degreeZero (onCycles (E.chain (obj X) (obj Y)) 0 (Z f)))) :
    (originalStrictClosedZero_inversionData31 L M W obj (@Z) one (@mul) E invEach).val =
      originalFunctor_of_strictClosedZero31 L obj (@Z) one (@mul) ⋙ closedHZeroReadbackFunctor31 E := rfl

#print axioms originalStrictClosedZero_inversionData_val31
end HigherReconstruction.PointRecovery.Morita.Table
end
