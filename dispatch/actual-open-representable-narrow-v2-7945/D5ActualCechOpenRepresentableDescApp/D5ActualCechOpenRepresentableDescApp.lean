import D5ActualCechOpenRepresentableSlot

/-! An actual section over the source open gives a map on each free
representable slot, using the same presheaf restriction on its generator.
The global morphism's naturality is a separate assertion. -/

noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite

universe u
variable {X : Scheme.{u}}

def nativeActualOpenFreeRepresentableDescApp (U : X.Opens)
    (M : PresheafOfModules.{u} X.ringCatSheaf.val) (x : M.obj (op U)) (V : X.Opensᵒᵖ) :
    nativeActualOpenFreeRepresentableSlot U V ⟶ M.obj V :=
  ModuleCat.ofHom (X := nativeActualOpenFreeRepresentableSlot U V) (Y := M.obj V)
    (Finsupp.linearCombination (X.ringCatSheaf.val.obj V)
      (fun q : V.unop ⟶ U => (show M.obj V from M.map q.op x)))

theorem nativeActualOpenFreeRepresentableDescApp_single (U : X.Opens)
    (M : PresheafOfModules.{u} X.ringCatSheaf.val) (x : M.obj (op U)) (V : X.Opensᵒᵖ)
    (q : V.unop ⟶ U) (a : X.ringCatSheaf.val.obj V) :
    let y : M.obj V := M.map q.op x
    nativeActualOpenFreeRepresentableDescApp U M x V (Finsupp.single q a) = a • y := by
  change (Finsupp.linearCombination (M := M.obj V) (X.ringCatSheaf.val.obj V)
      (fun g : V.unop ⟶ U => (show M.obj V from M.map g.op x))) (Finsupp.single q a) = _
  exact Finsupp.linearCombination_single (X.ringCatSheaf.val.obj V) a q

#print axioms nativeActualOpenFreeRepresentableDescApp_single
end HigherReconstruction.D5ActualAffine
end
