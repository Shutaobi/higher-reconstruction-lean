import D5ActualModuleInjectiveForgetsToPresheaf
import D5ActualCechOpenRepresentableOpenMapMono
import D5ActualCechOpenRepresentableEvalRead

/-! For a given injective module sheaf on the actual scheme, its literal
section restriction along each inclusion of opens is surjective. The
extension uses the monomorphism of the same free representables. This
does not assert existence of an injective presentation or compute RΓ. -/

noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite

universe u
variable {X : Scheme.{u}} {U V : X.Opens}

theorem nativeActualModuleInjective_openRestriction_surjective (h : V ⟶ U)
    (I : X.Modules) (hI : Injective I) :
    Function.Surjective (fun x : I.val.obj (op U) =>
      (show I.val.obj (op V) from I.val.map h.op x)) := by
  intro y
  let j := nativeActualOpenFreeRepresentableOpenMap h
  let g := nativeActualOpenFreeRepresentableDesc V I.val y
  letI : Mono j := nativeActualOpenFreeRepresentableOpenMap_mono h
  obtain ⟨w, hw⟩ := (nativeActualModuleInjective_presheaf I hI).factors g j
  refine ⟨nativeActualOpenFreeRepresentableEval U I.val w, ?_⟩
  have hb : j.app (op V) (nativeActualOpenFreeRepresentableGenerator V) = Finsupp.single h 1 := by
    change (nativeActualOpenFreeRepresentableOpenMap h).app (op V) (Finsupp.single (𝟙 V) 1) = _
    rw [nativeActualOpenFreeRepresentableOpenMap_single, Category.id_comp]
  have hc : w.app (op V) (Finsupp.single h 1) =
      nativeActualOpenFreeRepresentableEval V I.val (j ≫ w) := by
    change w.app (op V) (Finsupp.single h 1) =
      w.app (op V) (j.app (op V) (nativeActualOpenFreeRepresentableGenerator V))
    exact congrArg (fun z : (nativeActualOpenFreeRepresentable U).obj (op V) => w.app (op V) z) hb.symm
  calc
    _ = w.app (op V) (Finsupp.single h 1) :=
      (nativeActualOpenFreeRepresentableEval_read_one U I.val w (op V) h).symm
    _ = nativeActualOpenFreeRepresentableEval V I.val (j ≫ w) := hc
    _ = nativeActualOpenFreeRepresentableEval V I.val g :=
      congrArg (nativeActualOpenFreeRepresentableEval V I.val) hw
    _ = y := nativeActualOpenFreeRepresentableEval_desc V I.val y

#print axioms nativeActualModuleInjective_openRestriction_surjective
end HigherReconstruction.D5ActualAffine
end
