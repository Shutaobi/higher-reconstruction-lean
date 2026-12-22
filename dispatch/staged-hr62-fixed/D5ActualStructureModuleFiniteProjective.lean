import D5ActualAtlasEval
import Mathlib.Algebra.Module.Projective
import Mathlib.RingTheory.Finiteness.Basic

/-- Genuine structure sheaf as a sheaf of modules, on the actual scheme. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u

def nativeStructureModule (X : Scheme.{u}) : X.Modules :=
  SheafOfModules.unit X.ringCatSheaf

theorem nativeStructureModule_chart_finite_projective (X : Scheme.{u}) (W : X.Opens) :
    Module.Finite (chartRing W) (chartSections W (nativeStructureModule X)) ∧
      Module.Projective (chartRing W) (chartSections W (nativeStructureModule X)) := by
  change Module.Finite (chartRing W) (chartRing W) ∧ Module.Projective (chartRing W) (chartRing W)
  exact ⟨inferInstance,inferInstance⟩

#print axioms nativeStructureModule_chart_finite_projective

end HigherReconstruction.D5ActualAffine
end
