import D5ActualCechOpenRepresentableDesc

/-! The actual free representable's identity generator and its restriction.
In particular, evaluation of the morphism attached to a section recovers
that section on the very same open. -/

noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite

universe u
variable {X : Scheme.{u}}

abbrev nativeActualOpenFreeRepresentableGenerator (U : X.Opens) :
    (nativeActualOpenFreeRepresentable U).obj (op U) :=
  Finsupp.single (𝟙 U) 1

theorem nativeActualOpenFreeRepresentableGenerator_restrict (U : X.Opens)
    (V : X.Opensᵒᵖ) (q : V.unop ⟶ U) :
    (nativeActualOpenFreeRepresentable U).map q.op (nativeActualOpenFreeRepresentableGenerator U) =
      (Finsupp.single q 1 : (nativeActualOpenFreeRepresentable U).obj V) := by
  change nativeActualOpenFreeRepresentableRestrict U q.op (Finsupp.single (𝟙 U) 1) = _
  rw [nativeActualOpenFreeRepresentableRestrict_single]
  change Finsupp.single (q ≫ 𝟙 U) ((X.ringCatSheaf.val.map q.op).hom 1) = _
  rw [Category.comp_id, map_one]

def nativeActualOpenFreeRepresentableEval (U : X.Opens)
    (M : PresheafOfModules.{u} X.ringCatSheaf.val)
    (g : nativeActualOpenFreeRepresentable U ⟶ M) : M.obj (op U) :=
  g.app (op U) (nativeActualOpenFreeRepresentableGenerator U)

theorem nativeActualOpenFreeRepresentableEval_desc (U : X.Opens)
    (M : PresheafOfModules.{u} X.ringCatSheaf.val) (x : M.obj (op U)) :
    nativeActualOpenFreeRepresentableEval U M (nativeActualOpenFreeRepresentableDesc U M x) = x := by
  change nativeActualOpenFreeRepresentableDescApp U M x (op U) (Finsupp.single (𝟙 U) 1) = x
  rw [nativeActualOpenFreeRepresentableDescApp_single]
  let y : M.obj (op U) := M.map (𝟙 (op U)) x
  change (1 : ↑(X.ringCatSheaf.val.obj (op U))) • y = x
  rw [one_smul]
  let F := M.presheaf
  change (F.map (𝟙 (op U))).hom x = x
  exact congrArg (fun p : F.obj (op U) ⟶ F.obj (op U) => p.hom x) (F.map_id _)

#print axioms nativeActualOpenFreeRepresentableGenerator_restrict
#print axioms nativeActualOpenFreeRepresentableEval_desc
end HigherReconstruction.D5ActualAffine
end
