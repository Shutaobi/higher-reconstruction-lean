import HigherReconstruction.HHBarCharActualNativeSourceClassRoute

/-! The exact resolved comparison route, before any evaluation, is
injective. This lets equality on its literal bar map determine a
class on the same resolved absolute diagonal. -/
noncomputable section
namespace HigherReconstruction.DiagonalDGA.Morphism

open DiagonalRight DiagonalTower DiagonalEnriched DiagonalClasses
universe u v w
variable {k : Type u} [Field k] {R : Type v} [CommRing R]
  {φ : k →+* R} {A : Algebra.{u,w} k} {L : Algebra.{v,w} R}
  (α : Morphism φ A L) {M : ModuleR L.source} {P : ModuleR A.source}
  (J : Resolution M) (U : Resolution (α.res J.J))
  (β : Natural P (α.res M))

def actualResolvedClassRoute (m : ℤ) : H (maps J.J J.J) m → H (maps P U.J) m :=
  fun z => onH (before β U.J) m
    (onH (α.derived M U) m
      (reduceH φ (maps M J.J) m (onH (out J) m z)))

theorem actualResolvedClassRoute_inj (hα : Quasi α.f) (hβ : β.QuasiIso) (m : ℤ) :
    Function.Injective (α.actualResolvedClassRoute J U β m) :=
  ((onH_bij (before β U.J) (U.localizes _ _ β hβ) m).1).comp
    (((onH_bij (α.derived M U) (α.derived_quasi M U hα J.localizes) m).1).comp
      ((reduceH φ (maps M J.J) m).injective.comp
        (onH_bij (out J) (out_quasi J) m).1))

theorem actualResolvedClassRoute_sourceClass (hα : Quasi α.f) (hβ : β.QuasiIso)
    (m : ℤ) (z : H (maps P (α.res M)) m) :
    α.actualResolvedClassRoute J U β m (α.sourceClass J U hα β hβ z) =
      onH (postLinear P (α.resolved J U).unit) m z :=
  α.actualSourceClass_derived_route J U hα β hβ m z

#print axioms actualResolvedClassRoute_inj
#print axioms actualResolvedClassRoute_sourceClass
end HigherReconstruction.DiagonalDGA.Morphism
