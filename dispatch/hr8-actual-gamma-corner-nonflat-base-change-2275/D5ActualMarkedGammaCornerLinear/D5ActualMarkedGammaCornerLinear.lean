import D5ActualMarkedEndCornerLinear
import D5ActualGlobalStructureEndBaseAlgebra
import D5ActualGlobalMarkedCornerScalarProduct

/-! Express the same linear retract directly between the actual Γ(O)
ring and End(T). The scalar action is the specified top ring map and
the inclusion is the actual original corner unit, not an abstract
equivalence of coefficient rings. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {T : X.Modules} {B : Type u} [CommRing B]
variable (a : B →+* chartRing (⊤ : X.Opens))
variable (j : nativeStructureModule X ⟶ T) (p : T ⟶ nativeStructureModule X)

def actualMarkedGlobalGammaLiftLinear :
    let R : CommRingCat.{u} := X.presheaf.obj (op (⊤ : X.Opens))
    letI : Algebra B R := a.toAlgebra
    letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra a T
    R →ₗ[B] End T := by
  let R : CommRingCat.{u} := X.presheaf.obj (op (⊤ : X.Opens))
  letI : Algebra B R := a.toAlgebra
  letI : Algebra B (End (nativeStructureModule X)) := nativeActualGlobalEndBaseAlgebra a (nativeStructureModule X)
  letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra a T
  exact (actualMarkedGlobalCornerLiftLinear a j p).comp
    (nativeActualGlobalStructureEndBaseAlgEquiv X a).toLinearEquiv.toLinearMap

def actualMarkedGlobalGammaReadLinear :
    let R : CommRingCat.{u} := X.presheaf.obj (op (⊤ : X.Opens))
    letI : Algebra B R := a.toAlgebra
    letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra a T
    End T →ₗ[B] R := by
  let R : CommRingCat.{u} := X.presheaf.obj (op (⊤ : X.Opens))
  letI : Algebra B R := a.toAlgebra
  letI : Algebra B (End (nativeStructureModule X)) := nativeActualGlobalEndBaseAlgebra a (nativeStructureModule X)
  letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra a T
  exact (nativeActualGlobalStructureEndBaseAlgEquiv X a).symm.toLinearEquiv.toLinearMap.comp
    (actualMarkedGlobalCornerReadLinear a j p)

theorem actualMarkedGlobalGammaLinear_split (split : j ≫ p = 𝟙 (nativeStructureModule X))
    (r : chartRing (⊤ : X.Opens)) :
    actualMarkedGlobalGammaReadLinear a j p (actualMarkedGlobalGammaLiftLinear a j p r) = r := by
  let R : CommRingCat.{u} := X.presheaf.obj (op (⊤ : X.Opens))
  letI : Algebra B R := a.toAlgebra
  letI : Algebra B (End (nativeStructureModule X)) := nativeActualGlobalEndBaseAlgebra a (nativeStructureModule X)
  letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra a T
  let E : R ≃ₐ[B] End (nativeStructureModule X) := nativeActualGlobalStructureEndBaseAlgEquiv X a
  change E.symm (actualMarkedGlobalCornerReadLinear a j p (actualMarkedGlobalCornerLiftLinear a j p (E r))) = r
  rw [actualMarkedGlobalCornerLinear_split a j p split, E.symm_apply_apply]

theorem actualMarkedGlobalGammaLinear_mark (e₀ : End T) (mark : p ≫ j = e₀) (f : End T) :
    actualMarkedGlobalGammaLiftLinear a j p (actualMarkedGlobalGammaReadLinear a j p f) = e₀ * f * e₀ := by
  let R : CommRingCat.{u} := X.presheaf.obj (op (⊤ : X.Opens))
  letI : Algebra B R := a.toAlgebra
  letI : Algebra B (End (nativeStructureModule X)) := nativeActualGlobalEndBaseAlgebra a (nativeStructureModule X)
  letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra a T
  let E : R ≃ₐ[B] End (nativeStructureModule X) := nativeActualGlobalStructureEndBaseAlgEquiv X a
  change actualMarkedGlobalCornerLiftLinear a j p (E (E.symm (actualMarkedGlobalCornerReadLinear a j p f))) =
    e₀ * f * e₀
  rw [E.apply_symm_apply]
  exact actualMarkedGlobalCornerLinear_mark a j p e₀ mark f

theorem actualMarkedGlobalGammaLiftLinear_read (e₀ : End T) (mark : p ≫ j = e₀)
    (r : chartRing (⊤ : X.Opens)) :
    actualMarkedGlobalGammaLiftLinear a j p r = nativeActualGlobalEnd_scalarRingHom T r * e₀ :=
  actualMarkedGlobalCornerLift_scalar_eq j p e₀ mark r

#print axioms actualMarkedGlobalGammaLinear_split
#print axioms actualMarkedGlobalGammaLinear_mark
#print axioms actualMarkedGlobalGammaLiftLinear_read
end HigherReconstruction.D5ActualAffine
end
