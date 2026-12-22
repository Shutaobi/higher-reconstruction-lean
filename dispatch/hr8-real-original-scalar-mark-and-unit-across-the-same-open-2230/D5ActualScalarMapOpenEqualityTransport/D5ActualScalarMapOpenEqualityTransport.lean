import D5ActualEndOpenEqualityTransport
import D5ActualMarkedUnitSplitSheafReadback

/-! Change the name of a literal equal open of the very same scheme.
The scalar-valued local map and its marked/projection reads are
transported, without changing the actual scheme or section carrier. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {T : X.Modules} {U V : X.Opens}

def nativeActualScalarMapOpenCongr (same : U = V)
    (p : chartSections U T →ₗ[X.presheaf.obj (op U)] X.presheaf.obj (op U)) :
    chartSections V T →ₗ[X.presheaf.obj (op V)] X.presheaf.obj (op V) := by
  subst V
  exact p

theorem nativeActualScalarMapOpenCongr_splitOne (same : U = V)
    (j : nativeStructureModule X ⟶ T)
    (p : chartSections U T →ₗ[X.presheaf.obj (op U)] X.presheaf.obj (op U))
    (one : p (j.val.app (op U) (1 : chartRing U)) = 1) :
    nativeActualScalarMapOpenCongr same p (j.val.app (op V) (1 : chartRing V)) = 1 := by
  subst V
  exact one

theorem nativeActualScalarMapOpenCongr_mark (same : U = V)
    (j : nativeStructureModule X ⟶ T) (e : End T)
    (p : chartSections U T →ₗ[X.presheaf.obj (op U)] X.presheaf.obj (op U))
    (mark : ((j.val.app (op U)).hom).comp p = evalLinear U T e)
    (y : chartSections V T) :
    j.val.app (op V) (nativeActualScalarMapOpenCongr same p y) = evalLinear V T e y := by
  subst V
  exact LinearMap.congr_fun mark y

#print axioms nativeActualScalarMapOpenCongr_splitOne
#print axioms nativeActualScalarMapOpenCongr_mark
end HigherReconstruction.D5ActualAffine
end
