import D5ActualMarkedGlobalColumnMaps
import D5ActualUnitSectionReads

/-! The two literal marked actions are the left/right endpoint of
the global column. The proof identifies O→T arrows at their actual
global unit; it does not presume End evaluation is faithful. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {R : Type u} [CommRing R]
  (a : R →+* chartRing (⊤ : X.Opens))
variable {T : X.Modules} {e : End T}

theorem nativeActualMarkedGlobalColumnInclusion_read
    (j : nativeStructureModule X ⟶ T) (p : T ⟶ nativeStructureModule X)
    (P : NativeActualMarkedModuleSummand T e) (f : End T) :
    nativeActualMarkedGlobalColumnInclusion a p P (nativeActualMarkedGlobalColumnRead a j P f) =
      e * f * End.of (p ≫ j) := by
  let v : NativeActualGlobalSections T := j.val.app (op (⊤ : X.Opens)) (1 : chartRing (⊤ : X.Opens))
  let y : NativeActualGlobalSections T := nativeActualGlobalEndPush a T f v
  let z : NativeActualGlobalSections T :=
    nativeActualGlobalSectionBaseMap a P.incl (nativeActualGlobalSectionBaseMap a P.proj y)
  have hu : nativeActualUnitInclusionOfSection T z = j ≫ f ≫ e := by
    apply nativeActualUnitArrow_eq_of_globalUnit T
    rw [nativeActualUnitInclusionOfSection_reads, nativeActualGlobalSectionRestriction_id]
    change z = (j ≫ f ≫ e).val.app (op (⊤ : X.Opens)) (1 : chartRing (⊤ : X.Opens))
    calc
      z = nativeActualGlobalSectionBaseMap a (P.proj ≫ P.incl) y :=
        (nativeActualGlobalSectionBaseMap_comp_apply a P.proj P.incl y).symm
      _ = nativeActualGlobalSectionBaseMap a e y :=
        congrArg (fun f' : End T => nativeActualGlobalSectionBaseMap a f' y) P.mark
      _ = _ := rfl
  change p ≫ nativeActualUnitInclusionOfSection T z = (p ≫ j) ≫ (f ≫ e)
  simp only [hu, Category.assoc]

#print axioms nativeActualMarkedGlobalColumnInclusion_read
end HigherReconstruction.D5ActualAffine
end
