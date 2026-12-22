import D5ActualMeetTopModuleIso
import D5ActualGlobalEndAlgebraScalar
import D5ActualOriginalCechMeetEndFaceRead

/-! Conjugation by the actual original top-meet iso. Its inside reads
are evaluations of the very same global end of T, on every open. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}}

def nativeActualMeetTopEndRingEquiv (T : X.Modules) :
    End T ≃+* End (nativeActualMeetCoefficientSheaf (⊤ : X.Opens) T) := by
  let e := nativeActualMeetTopModuleIso T
  exact
    { toFun := fun f => e.inv ≫ f ≫ e.hom
      invFun := fun f => e.hom ≫ f ≫ e.inv
      left_inv f := by simp [Category.assoc]
      right_inv f := by simp [Category.assoc]
      map_add' f g := by
        change e.inv ≫ (f + g) ≫ e.hom = (e.inv ≫ f ≫ e.hom) + (e.inv ≫ g ≫ e.hom)
        rw [Preadditive.add_comp, Preadditive.comp_add]
      map_mul' f g := by
        change e.inv ≫ (g ≫ f) ≫ e.hom =
          (e.inv ≫ g ≫ e.hom) ≫ (e.inv ≫ f ≫ e.hom)
        simp [Category.assoc] }

theorem nativeActualMeetTopEndRingEquiv_apply (T : X.Modules) (f : End T) :
    nativeActualMeetTopEndRingEquiv T f =
      (nativeActualMeetTopModuleIso T).inv ≫ f ≫ (nativeActualMeetTopModuleIso T).hom := rfl

theorem nativeActualMeetTopEndRingEquiv_insideRead (T : X.Modules) (V : X.Opens) (f : End T) :
    nativeActualMeetInsideEndRead (⊤ : X.Opens) V le_top T (nativeActualMeetTopEndRingEquiv T f) =
      evalLinear V T f := by
  apply LinearMap.ext
  intro x
  let e := nativeActualMeetSectionsInsideEquiv (⊤ : X.Opens) V le_top T
  let C := nativeActualMeetCoefficientSheaf (⊤ : X.Opens) T
  let g := nativeActualMeetTopEndRingEquiv T f
  apply e.injective
  calc
    _ = evalLinear V C g (e x) := nativeActualMeetInsideEndRead_eval (⊤ : X.Opens) V le_top T g x
    _ = e (evalLinear V T f (e.symm (e x))) := rfl
    _ = _ := by rw [e.symm_apply_apply]

#print axioms nativeActualMeetTopEndRingEquiv
#print axioms nativeActualMeetTopEndRingEquiv_apply
#print axioms nativeActualMeetTopEndRingEquiv_insideRead
end HigherReconstruction.D5ActualAffine
end
