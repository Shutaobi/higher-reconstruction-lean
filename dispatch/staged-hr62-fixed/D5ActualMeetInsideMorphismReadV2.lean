import D5ActualOriginalCechMeetEndFaceRead
import D5ActualMeetCoefficientModuleMap

/-! Actual read of a morphism between two meet coefficients on an
inside open. It uses both specified section equivalences and
agrees with the original End read on endomorphisms. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {M N P : X.Modules}

def nativeActualMeetInsideMorphismRead (W V : X.Opens) (h : V ≤ W)
    (f : nativeActualMeetCoefficientSheaf W M ⟶ nativeActualMeetCoefficientSheaf W N) :
    chartSections V M →ₗ[chartRing V] chartSections V N :=
  let eM := nativeActualMeetSectionsInsideEquiv W V h M
  let eN := nativeActualMeetSectionsInsideEquiv W V h N
  eN.symm.toLinearMap.comp ((f.val.app (op V)).hom.comp eM.toLinearMap)

theorem nativeActualMeetInsideMorphismRead_comp (W V : X.Opens) (h : V ≤ W)
    (f : nativeActualMeetCoefficientSheaf W M ⟶ nativeActualMeetCoefficientSheaf W N)
    (g : nativeActualMeetCoefficientSheaf W N ⟶ nativeActualMeetCoefficientSheaf W P) :
    nativeActualMeetInsideMorphismRead W V h (f ≫ g) =
      (nativeActualMeetInsideMorphismRead W V h g).comp (nativeActualMeetInsideMorphismRead W V h f) := by
  let eM := nativeActualMeetSectionsInsideEquiv W V h M
  let eN := nativeActualMeetSectionsInsideEquiv W V h N
  let eP := nativeActualMeetSectionsInsideEquiv W V h P
  let F := f.val.app (op V)
  let G := g.val.app (op V)
  apply LinearMap.ext
  intro x
  change eP.symm (G (F (eM x))) = eP.symm (G (eN (eN.symm (F (eM x)))))
  rw [LinearEquiv.apply_symm_apply]

theorem nativeActualMeetInsideMorphismRead_global (W V : X.Opens) (h : V ≤ W) (f : M ⟶ N) :
    nativeActualMeetInsideMorphismRead W V h (nativeActualMeetCoefficientModuleMap W f) =
      (f.val.app (op V)).hom := by
  let eM := nativeActualMeetSectionsInsideEquiv W V h M
  let eN := nativeActualMeetSectionsInsideEquiv W V h N
  apply LinearMap.ext
  intro x
  apply eN.injective
  change eN (eN.symm ((nativeActualMeetCoefficientModuleMap W f).val.app (op V) (eM x))) =
    eN (f.val.app (op V) x)
  rw [LinearEquiv.apply_symm_apply]
  simp only [eM, eN, nativeActualMeetSectionsInsideEquiv_apply]
  let r : op V ⟶ op (V ⊓ W) := (homOfLE (inf_le_left : V ⊓ W ≤ V)).op
  change f.val.app (op (V ⊓ W)) (M.val.map r x) = N.val.map r (f.val.app (op V) x)
  exact PresheafOfModules.naturality_apply f.val r x

theorem nativeActualMeetInsideMorphismRead_end (W V : X.Opens) (h : V ≤ W)
    (f : End (nativeActualMeetCoefficientSheaf W M)) :
    nativeActualMeetInsideMorphismRead W V h f = nativeActualMeetInsideEndRead W V h M f :=
  rfl

#print axioms nativeActualMeetInsideMorphismRead_comp
#print axioms nativeActualMeetInsideMorphismRead_global
#print axioms nativeActualMeetInsideMorphismRead_end
end HigherReconstruction.D5ActualAffine
end
