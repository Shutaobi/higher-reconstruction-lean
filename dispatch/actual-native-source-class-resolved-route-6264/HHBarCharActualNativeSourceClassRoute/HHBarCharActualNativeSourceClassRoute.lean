import HigherReconstruction.HHBarCharActualNativeBeforeComposition
import HigherReconstruction.HHBarCharActualNativeDerivedBeforeSquare
import HigherReconstruction.DiagonalRestrictedSource

/-! The literal resolved route of the existing sourceClass,
before applying the fixed-unit test. This determines its H-class,
rather than only its characteristic value. -/
noncomputable section
namespace HigherReconstruction.DiagonalDGA.Morphism

open DiagonalRight DiagonalTower DiagonalEnriched DiagonalClasses DiagonalAction
universe u v w
variable {k : Type u} [Field k] {R : Type v} [CommRing R]
  {φ : k →+* R} {A : Algebra.{u,w} k} {L : Algebra.{v,w} R}
  (α : Morphism φ A L) {M : ModuleR L.source} {P : ModuleR A.source}
  (J : Resolution M) (U : Resolution (α.res J.J))

theorem actualSourceClass_derived_route (hα : Quasi α.f)
    (β : Natural P (α.res M)) (hβ : β.QuasiIso) (m : ℤ)
    (z : H (maps P (α.res M)) m) :
    onH (before β U.J) m
      (onH (α.derived M U) m
        (reduceH φ (maps M J.J) m
          (onH (out J) m (α.sourceClass J U hα β hβ z)))) =
    onH (postLinear P (α.resolved J U).unit) m z := by
  let t := resolveClass (α.resolved J U) β hβ m z
  let q := α.sourceClass J U hα β hβ z
  let hD := α.derived_quasi J.J U hα J.localizes
  let e := α.restriction U hD m
  have he : e q = t := e.apply_symm_apply t
  have hr : onH (α.derived J.J U) m (reduceH φ (maps J.J J.J) m q) =
      onH (out U) m t :=
    (α.restriction_square U hD q).symm.trans (congrArg (onH (out U) m) he)
  have hd : onH (α.derived M U) m
      (reduceH φ (maps M J.J) m (onH (out J) m q)) =
      onH (before (α.resNat J.unit) U.J) m (onH (out U) m t) :=
    (α.actualDerived_before_onH J.unit U m q).symm.trans
      (congrArg (onH (before (α.resNat J.unit) U.J) m) hr)
  calc
    _ = onH (before β U.J) m (onH (before (α.resNat J.unit) U.J) m (onH (out U) m t)) :=
      congrArg (onH (before β U.J) m) hd
    _ = onH (before β U.J) m (onH (before (α.resolved J U).unit U.J) m t) :=
      congrArg (onH (before β U.J) m) (actualBefore_comp_onH (α.resNat J.unit) U.unit m t)
    _ = onH (before ((α.resolved J U).unit.comp β) U.J) m t :=
      actualBefore_comp_onH β (α.resolved J U).unit m t
    _ = _ := resolveClass_spec (α.resolved J U) β hβ z

#print axioms actualSourceClass_derived_route
end HigherReconstruction.DiagonalDGA.Morphism
