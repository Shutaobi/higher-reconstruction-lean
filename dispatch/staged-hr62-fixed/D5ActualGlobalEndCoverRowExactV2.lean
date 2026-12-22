import D5ActualAffineEndCoverClosed
import D5ActualGlobalEndAlgebraScalar

/-! The upper equalizer row before cutting: literal End(T), not
End of Γ(X,T) which has not yet been identified with it. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open NativeActualCechLocalizedFaces
universe u v
variable {X : Scheme.{u}} {T : X.Modules} {I : Type v}
variable {B : Type u} [CommRing B]

def nativeActualGlobalEndCoverEntry
    (a : B →+* chartRing (⊤ : X.Opens)) (U : I → X.Opens) (T : X.Modules) :
    letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra a T
    letI : ∀ i, Module B (NativeActualEndOnOpen T (U i)) :=
      fun i => nativeActualEndOnOpenBaseModule a (U i) T
    End T →ₗ[B] (∀ i, NativeActualEndOnOpen T (U i)) := by
  letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra a T
  letI (i : I) : Algebra B (NativeActualEndOnOpen T (U i)) :=
    nativeActualEndOnOpenBaseAlgebra a (U i) T
  exact LinearMap.pi fun i => (nativeActualGlobalEnd_evalAlg a (U i) T).toLinearMap

theorem nativeActualGlobalEndCoverEntry_apply
    (a : B →+* chartRing (⊤ : X.Opens)) (U : I → X.Opens) (T : X.Modules) (f : End T) (i : I) :
    nativeActualGlobalEndCoverEntry a U T f i = evalLinear (U i) T f := rfl

theorem nativeActualGlobalEndCoverEntry_injective
    (a : B →+* chartRing (⊤ : X.Opens)) (U : I → X.Opens) (cover : (⨆ i, U i) = ⊤)
    (C : ∀ i, NativeOriginalAtlasOverlapData T (U i) (U i)) :
    Function.Injective (nativeActualGlobalEndCoverEntry a U T) := by
  intro f g e
  apply nativeActualAtlas_sheafEnd_separated U cover T f g
  intro i V h x
  have read : evalLinear (U i) T f = evalLinear (U i) T g := congrFun e i
  have h' := (C i).localEnd_agreeAt_of_top
    (globalEnd_onOriginalChart (U i) f) (globalEnd_onOriginalChart (U i) g) read V h
  exact LinearMap.congr_fun h' x

theorem nativeActualGlobalEndCoverEntry_exact
    (a : B →+* chartRing (⊤ : X.Opens)) (U : I → X.Opens) (cover : (⨆ i, U i) = ⊤)
    (C : ∀ i, NativeOriginalAtlasOverlapData T (U i) (U i))
    (overlap : ∀ i j, NativeOriginalAtlasOverlapData T (U i) (U j)) :
    Function.Exact (nativeActualGlobalEndCoverEntry a U T)
      (nativeActualAffineEndCoverDifference a U C) := by
  intro f
  constructor
  · intro closed
    let P := nativeActualAffineEndCoverLocalFamily U C f
    let h := nativeActualAffineEndCoverLocalFamily_agree a U C overlap f closed
    refine ⟨nativeActualAtlasEnd_gluedSheaf U cover T P h, funext fun i => ?_⟩
    apply LinearMap.ext
    intro x
    exact (nativeActualAtlasEnd_gluedSheaf_restrict U cover T P h i (U i) le_rfl x).trans
      (LinearMap.congr_fun ((C i).chartEndFromTop (f i)).property x)
  · rintro ⟨f, rfl⟩
    funext p
    rw [nativeActualAffineEndCoverDifference_apply, nativeActualGlobalEndCoverEntry_apply,
      nativeActualGlobalEndCoverEntry_apply]
    apply sub_eq_zero.mpr
    exact ((C p.1).chartEndRestrictLinear_same_global a inf_le_left f).trans
      ((C p.2).chartEndRestrictLinear_same_global a inf_le_right f).symm

#print axioms nativeActualGlobalEndCoverEntry
#print axioms nativeActualGlobalEndCoverEntry_apply
#print axioms nativeActualGlobalEndCoverEntry_injective
#print axioms nativeActualGlobalEndCoverEntry_exact
end HigherReconstruction.D5ActualAffine
end
