import D5ActualGlobalEndTensorScalarRead

/-! Changing only the two names of equal actual scalar maps leaves
the value on the extension of every original endomorphism unchanged.
In particular it does not select a new lift of the old free vertex. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeActualGlobalEndTensorScalarRead
open AlgebraicGeometry CategoryTheory
open scoped TensorProduct
universe u
variable {X Y : Scheme.{u}} {B A : Type u} [CommRing B] [CommRing A] [Algebra B A]
variable {g : Y ⟶ X} {T : X.Modules} {T' : Y.Modules}
variable {aX bX : B →+* chartRing (⊤ : X.Opens)} {aY bY : A →+* chartRing (⊤ : Y.Opens)}

theorem congrScalars_one_tmul
    (D : NativeActualGlobalEndTensorScalarRead g T T' aX aY)
    (sameX : aX = bX) (sameY : aY = bY) (e : End T) :
    (letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra bX T
     (D.congrScalars sameX sameY).ringIso ((1 : A) ⊗ₜ[B] e)) =
    (letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra aX T
     D.ringIso ((1 : A) ⊗ₜ[B] e)) := by
  subst bX
  subst bY
  rfl

#print axioms congrScalars_one_tmul
end HigherReconstruction.D5ActualAffine.NativeActualGlobalEndTensorScalarRead
end
