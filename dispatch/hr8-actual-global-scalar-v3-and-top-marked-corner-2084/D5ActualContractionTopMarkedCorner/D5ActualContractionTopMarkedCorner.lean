import D5ActualGlobalStructureEndScalar
import D5ActualMarkedGlobalEndCorner

/-! Read the genuine affine contraction base in the marked O corner.
The required input is invertibility of the actual structure unit
O_S → p_*O_X (not existence of some abstract ring equivalence).
For a proper birational morphism of integral schemes with normal
target this is the Stein-factorization input, Stacks 0AY8; proving
those conditions for the actual completed contraction is separate. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {D : CommRingCat.{u}}

theorem nativeActualContraction_appTop_isIso
    (π : X ⟶ Spec D) (structureUnit : IsIso π.c) : IsIso π.appTop := by
  letI : IsIso π.c := structureUnit
  exact NatIso.isIso_app_of_isIso π.c (op (⊤ : (Spec D).Opens))

def nativeActualContractionGammaRingEquiv
    (π : X ⟶ Spec D) (structureUnit : IsIso π.c) : D ≃+* chartRing (⊤ : X.Opens) := by
  letI : IsIso π.appTop := nativeActualContraction_appTop_isIso π structureUnit
  exact ((Scheme.ΓSpecIso D).symm ≪≫ asIso π.appTop).commRingCatIsoToRingEquiv

theorem nativeActualContractionGammaRingEquiv_read
    (π : X ⟶ Spec D) (structureUnit : IsIso π.c) (r : D) :
    nativeActualContractionGammaRingEquiv π structureUnit r =
      ((Scheme.ΓSpecIso D).inv ≫ π.appTop).hom r := rfl

def nativeActualContractionMarkedGammaCorner
    (π : X ⟶ Spec D) (structureUnit : IsIso π.c)
    {T : X.Modules} (j : nativeStructureModule X ⟶ T) (p : T ⟶ nativeStructureModule X)
    (split : j ≫ p = 𝟙 (nativeStructureModule X)) (e₀ : End T) (mark : p ≫ j = e₀) :
    D ≃ {f : End T // e₀ ≫ f ≫ e₀ = f} :=
  (nativeActualContractionGammaRingEquiv π structureUnit).toEquiv.trans
    ((nativeActualGlobalStructureEndRingEquiv X).toEquiv.trans (actualMarkedGlobalCornerEquiv j p split e₀ mark))

theorem nativeActualContractionMarkedGammaCorner_read
    (π : X ⟶ Spec D) (structureUnit : IsIso π.c)
    {T : X.Modules} (j : nativeStructureModule X ⟶ T) (p : T ⟶ nativeStructureModule X)
    (split : j ≫ p = 𝟙 (nativeStructureModule X)) (e₀ : End T) (mark : p ≫ j = e₀) (r : D) :
    (nativeActualContractionMarkedGammaCorner π structureUnit j p split e₀ mark r).val =
      actualMarkedGlobalCornerLift j p
        (nativeActualGlobalEnd_scalar (nativeStructureModule X) (((Scheme.ΓSpecIso D).inv ≫ π.appTop).hom r)) := rfl

#print axioms nativeActualContraction_appTop_isIso
#print axioms nativeActualContractionGammaRingEquiv_read
#print axioms nativeActualContractionMarkedGammaCorner_read
end HigherReconstruction.D5ActualAffine
end
