import D5ActualRelativeSectionUnitDirectImageHom
import D5ActualRelativeSectionUnitAlongComposite

/-! The actual direct image represents grouping two genuine inverse
opens. This is an equivalence on relative section units themselves,
before any chosen universal unit or affine hypotheses. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeActualRelativeSectionUnit
open AlgebraicGeometry CategoryTheory
universe u
variable {X Y Z : Scheme.{u}} {g : Y ⟶ X} {h : Z ⟶ Y}
variable {U : X.Modules} {V : Y.Modules} {W P : Z.Modules}

def throughDirectImage :
    NativeActualRelativeSectionUnit (h ≫ g) U P ≃
      NativeActualRelativeSectionUnit g U (nativeActualModuleDirectImage h P) where
  toFun z := { nat := z.nat, smul_app := z.smul_app }
  invFun z := { nat := z.nat, smul_app := z.smul_app }
  left_inv z := eq_of_nat rfl
  right_inv z := eq_of_nat rfl

theorem throughDirectImage_composite_postcompose
    (η : NativeActualRelativeSectionUnit g U V)
    (θ : NativeActualRelativeSectionUnit h V W) (f : W ⟶ P) :
    throughDirectImage ((η.alongComposite θ).postcompose f) =
      η.postcompose ((θ.postcompose f).toDirectImageHom) := by
  apply eq_of_nat
  ext Q x
  rfl

#print axioms throughDirectImage
#print axioms throughDirectImage_composite_postcompose
end HigherReconstruction.D5ActualAffine.NativeActualRelativeSectionUnit
end
