import D5ActualCechMarkedScalarCorner

/-! The actual marked O-summand is a split submodule of the true global
endomorphism algebra, with respect to the genuine Γ(O) base action.
The represented projector is x ↦ e₀*x*e₀. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {T : X.Modules} {B : Type u} [CommRing B]
variable (a : B →+* chartRing (⊤ : X.Opens))
variable (j : nativeStructureModule X ⟶ T) (p : T ⟶ nativeStructureModule X)

def actualMarkedGlobalCornerLiftLinear :
    letI : Algebra B (End (nativeStructureModule X)) := nativeActualGlobalEndBaseAlgebra a (nativeStructureModule X)
    letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra a T
    End (nativeStructureModule X) →ₗ[B] End T := by
  let O := nativeStructureModule X
  letI : Algebra B (End O) := nativeActualGlobalEndBaseAlgebra a O
  letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra a T
  refine { toFun := actualMarkedGlobalCornerLift j p, map_add' := ?_, map_smul' := ?_ }
  · intro f g
    apply nativeActualGlobalEnd_ext T
    intro W x
    let y : chartSections W O := p.val.app (op W) x
    let jW : chartSections W O →ₗ[chartRing W] chartSections W T := (j.val.app (op W)).hom
    change jW (evalLinear W O f y + evalLinear W O g y) =
      jW (evalLinear W O f y) + jW (evalLinear W O g y)
    exact jW.map_add _ _
  · intro r f
    apply nativeActualGlobalEnd_ext T
    intro W x
    let y : chartSections W O := p.val.app (op W) x
    let jW : chartSections W O →ₗ[chartRing W] chartSections W T := (j.val.app (op W)).hom
    let b : chartRing W := nativeActualOpenRingRestriction ⊤ W le_top (a r)
    change jW (b • evalLinear W O f y) = b • jW (evalLinear W O f y)
    exact jW.map_smul _ _

def actualMarkedGlobalCornerReadLinear :
    letI : Algebra B (End (nativeStructureModule X)) := nativeActualGlobalEndBaseAlgebra a (nativeStructureModule X)
    letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra a T
    End T →ₗ[B] End (nativeStructureModule X) := by
  let O := nativeStructureModule X
  letI : Algebra B (End O) := nativeActualGlobalEndBaseAlgebra a O
  letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra a T
  refine { toFun := actualMarkedGlobalCornerRead j p, map_add' := ?_, map_smul' := ?_ }
  · intro f g
    apply nativeActualGlobalEnd_ext O
    intro W x
    let y : chartSections W T := j.val.app (op W) x
    let pW : chartSections W T →ₗ[chartRing W] chartSections W O := (p.val.app (op W)).hom
    change pW (evalLinear W T f y + evalLinear W T g y) =
      pW (evalLinear W T f y) + pW (evalLinear W T g y)
    exact pW.map_add _ _
  · intro r f
    apply nativeActualGlobalEnd_ext O
    intro W x
    let y : chartSections W T := j.val.app (op W) x
    let pW : chartSections W T →ₗ[chartRing W] chartSections W O := (p.val.app (op W)).hom
    let b : chartRing W := nativeActualOpenRingRestriction ⊤ W le_top (a r)
    change pW (b • evalLinear W T f y) = b • pW (evalLinear W T f y)
    exact pW.map_smul _ _

theorem actualMarkedGlobalCornerLinear_split (split : j ≫ p = 𝟙 (nativeStructureModule X))
    (f : End (nativeStructureModule X)) :
    actualMarkedGlobalCornerReadLinear a j p (actualMarkedGlobalCornerLiftLinear a j p f) = f :=
  actualMarkedGlobalCorner_read_lift j p split f

theorem actualMarkedGlobalCornerLinear_mark (e₀ : End T) (mark : p ≫ j = e₀) (f : End T) :
    actualMarkedGlobalCornerLiftLinear a j p (actualMarkedGlobalCornerReadLinear a j p f) = e₀ * f * e₀ :=
  actualMarkedGlobalCorner_lift_read j p e₀ mark f

#print axioms actualMarkedGlobalCornerLiftLinear
#print axioms actualMarkedGlobalCornerReadLinear
#print axioms actualMarkedGlobalCornerLinear_split
#print axioms actualMarkedGlobalCornerLinear_mark
end HigherReconstruction.D5ActualAffine
end
