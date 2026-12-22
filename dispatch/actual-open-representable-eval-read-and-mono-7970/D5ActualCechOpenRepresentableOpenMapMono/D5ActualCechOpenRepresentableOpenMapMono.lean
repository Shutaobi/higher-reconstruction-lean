import D5ActualCechOpenRepresentableOpenMap

/-! The map of free representables for an actual inclusion is monic:
on each actual open it reindexes finite support along an injective
postcomposition of thin open arrows, without changing coefficients. -/

noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite

universe u
variable {X : Scheme.{u}} {U V : X.Opens}

theorem nativeActualOpenFreeRepresentableOpenMap_injective (h : V ⟶ U) (W : X.Opensᵒᵖ) :
    Function.Injective (fun x : (nativeActualOpenFreeRepresentable V).obj W =>
      (nativeActualOpenFreeRepresentableOpenMap h).app W x) := by
  let k : (W.unop ⟶ V) → (W.unop ⟶ U) := fun q => q ≫ h
  have hk : Function.Injective k := fun _ _ _ => Subsingleton.elim _ _
  let R := (X.ringCatSheaf.val.obj W : Type u)
  let f : ((W.unop ⟶ V) →₀ R) →+ ((W.unop ⟶ U) →₀ R) :=
    ((nativeActualOpenFreeRepresentableOpenMap h).app W).hom.toAddMonoidHom
  have hf : f = Finsupp.mapDomain.addMonoidHom k := by
    apply Finsupp.addHom_ext
    intro q a
    change (nativeActualOpenFreeRepresentableOpenMap h).app W (Finsupp.single q a) =
      Finsupp.mapDomain k (Finsupp.single q a)
    rw [Finsupp.mapDomain_single]
    exact nativeActualOpenFreeRepresentableOpenMap_single h W q a
  intro x y hxy
  apply Finsupp.mapDomain_injective hk
  change Finsupp.mapDomain.addMonoidHom k x = Finsupp.mapDomain.addMonoidHom k y
  rw [← hf]
  exact hxy

theorem nativeActualOpenFreeRepresentableOpenMap_mono (h : V ⟶ U) :
    Mono (nativeActualOpenFreeRepresentableOpenMap h) := by
  constructor
  intro Z g k e
  apply PresheafOfModules.hom_ext
  intro W
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply nativeActualOpenFreeRepresentableOpenMap_injective h W
  exact congrArg (fun l : Z ⟶ nativeActualOpenFreeRepresentable U => l.app W x) e

#print axioms nativeActualOpenFreeRepresentableOpenMap_injective
#print axioms nativeActualOpenFreeRepresentableOpenMap_mono
end HigherReconstruction.D5ActualAffine
end
