import D5ActualCechOpenRepresentableEvalRead

/-! Actual module-presheaf Yoneda at the fixed open: from the actual
free representable, evaluate a morphism at the identity generator and
inverse by genuine restriction of that section to the indicated open. -/

noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite

universe u
variable {X : Scheme.{u}}

def nativeActualOpenFreeRepresentableEquiv (U : X.Opens)
    (M : PresheafOfModules.{u} X.ringCatSheaf.val) :
    (nativeActualOpenFreeRepresentable U ⟶ M) ≃ M.obj (op U) where
  toFun := nativeActualOpenFreeRepresentableEval U M
  invFun := nativeActualOpenFreeRepresentableDesc U M
  left_inv g := by
    apply PresheafOfModules.hom_ext
    intro V
    apply ModuleCat.hom_ext
    apply LinearMap.toAddMonoidHom_injective
    apply Finsupp.addHom_ext
    intro q a
    change nativeActualOpenFreeRepresentableDescApp U M
        (nativeActualOpenFreeRepresentableEval U M g) V (Finsupp.single q a) =
      g.app V (Finsupp.single q a)
    exact (nativeActualOpenFreeRepresentableDescApp_single U M
      (nativeActualOpenFreeRepresentableEval U M g) V q a).trans
      (nativeActualOpenFreeRepresentableEval_read U M g V q a).symm
  right_inv := nativeActualOpenFreeRepresentableEval_desc U M

#print axioms nativeActualOpenFreeRepresentableEquiv
end HigherReconstruction.D5ActualAffine
end
