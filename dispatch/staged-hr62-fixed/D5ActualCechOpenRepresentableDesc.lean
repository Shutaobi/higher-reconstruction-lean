import D5ActualCechOpenRepresentablePresheaf
import D5ActualCechOpenRepresentableDescApp

/-! The actual restriction maps of a module presheaf make the free
representable slot maps from a section into a morphism of module
presheaves over the original scheme. -/

noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite

universe u
variable {X : Scheme.{u}}

def nativeActualOpenFreeRepresentableDesc (U : X.Opens)
    (M : PresheafOfModules.{u} X.ringCatSheaf.val) (x : M.obj (op U)) :
    nativeActualOpenFreeRepresentable U ⟶ M where
  app V := nativeActualOpenFreeRepresentableDescApp U M x V
  naturality {V W} f := by
    apply ModuleCat.hom_ext
    apply Finsupp.lhom_ext
    intro q a
    change nativeActualOpenFreeRepresentableDescApp U M x W
        (nativeActualOpenFreeRepresentableRestrict U f (Finsupp.single q a)) =
      M.map f (nativeActualOpenFreeRepresentableDescApp U M x V (Finsupp.single q a))
    rw [nativeActualOpenFreeRepresentableRestrict_single U f q a,
      nativeActualOpenFreeRepresentableDescApp_single U M x W
        (f.unop ≫ q) ((X.ringCatSheaf.val.map f).hom a),
      nativeActualOpenFreeRepresentableDescApp_single U M x V q a]
    let y : M.obj V := M.map q.op x
    let z : M.obj W := M.map (f.unop ≫ q).op x
    change (X.ringCatSheaf.val.map f).hom a • z = M.map f (a • y)
    have hz : z = M.map f y := by
      let F := M.presheaf
      change (F.map (q.op ≫ f)).hom x = (F.map f).hom ((F.map q.op).hom x)
      exact congrArg (fun p : F.obj (op U) ⟶ F.obj W => p.hom x) (F.map_comp q.op f)
    exact (congrArg (fun v : M.obj W => (X.ringCatSheaf.val.map f).hom a • v) hz).trans
      (M.map_smul f a y).symm

#print axioms nativeActualOpenFreeRepresentableDesc
end HigherReconstruction.D5ActualAffine
end
