import D5ActualGlobalHZeroActsOnOriginalUnit

/-! Read the actual degree-zero action on the same singleton open,
written by a different but literally equal original open expression. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeActualGlobalHZeroWithRead
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open scoped TensorProduct
universe u
variable {X Y : Scheme.{u}} {B A : Type u} [CommRing B] [CommRing A] [Algebra B A]
variable {m : ℕ} {g : Y ⟶ X} {U : Fin m → X.Opens} {T : X.Modules} {T' : Y.Modules}
variable {aX : B →+* chartRing (⊤ : X.Opens)} {aY : A →+* chartRing (⊤ : Y.Opens)}
variable {C : NativeActualCechPullbackData g U T T' aX aY} {P : NativeActualCechLocalizedFaces U T}

theorem ringIso_one_tmul_acts_on_equal_original_singleton
    (H : NativeActualGlobalHZeroWithRead C P) (f : End T) (s : Intersection m 0)
    (W : X.Opens) (same : W = nativeActualCechZeroOpen U s) (x : chartSections W T) :
    letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra aX T
    evalLinear (g ⁻¹ᵁ W) T' (H.ringIso ((1 : A) ⊗ₜ[B] f)) (C.unitNat.app (op W) x) =
      C.unitNat.app (op W) (evalLinear W T f x) := by
  subst W
  exact H.ringIso_one_tmul_acts_on_actual_inverse_section f s x

#print axioms ringIso_one_tmul_acts_on_equal_original_singleton
end HigherReconstruction.D5ActualAffine.NativeActualGlobalHZeroWithRead
end
