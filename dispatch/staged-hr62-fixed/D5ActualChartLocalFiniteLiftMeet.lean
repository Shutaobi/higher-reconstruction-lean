import D5ActualMeetCoefficientModuleMap
import D5ActualChartLocalFiniteLiftNaturality
import D5ActualChartLocalFiniteLiftRightInverse

/-! Package the same finite local lift as a morphism of actual
meet coefficients. Its section at a test open V uses the fixed
frame and fixed lifts on V ∩ U. No global morphism from T to M
is produced. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u v

variable {X : Scheme.{u}} {T M : X.Modules} {U : X.Opens}
variable {I : Type v} [Fintype I]

def nativeActualChartLocalFiniteLiftMeetNat
    (P : NativeActualChartFreeRetract T U I) (w : I → chartSections U M) :
    nativeActualMeetSections U T ⟶ nativeActualMeetSections U M where
  app V := AddCommGrpCat.ofHom
    (nativeActualChartLocalFiniteLift P w (V.unop ⊓ U) inf_le_right).toAddMonoidHom
  naturality := by
    intro V W f
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro x
    let h : W.unop ⊓ U ≤ V.unop ⊓ U := inf_le_inf_right U (leOfHom f.unop)
    change nativeActualChartLocalFiniteLift P w (W.unop ⊓ U) (h.trans inf_le_right)
        (nativeActualSectionsRestriction (V.unop ⊓ U) (W.unop ⊓ U) h T x) =
      nativeActualSectionsRestriction (V.unop ⊓ U) (W.unop ⊓ U) h M
        (nativeActualChartLocalFiniteLift P w (V.unop ⊓ U) inf_le_right x)
    exact (nativeActualChartLocalFiniteLift_natural P w inf_le_right h x).symm

def nativeActualChartLocalFiniteLiftMeet
    (P : NativeActualChartFreeRetract T U I) (w : I → chartSections U M) :
    nativeActualMeetCoefficientSheaf U T ⟶ nativeActualMeetCoefficientSheaf U M := by
  refine ⟨PresheafOfModules.homMk (nativeActualChartLocalFiniteLiftMeetNat P w) ?_⟩
  intro V r x
  let W := V.unop ⊓ U
  let a : V ⟶ op W := (homOfLE (inf_le_left : W ≤ V.unop)).op
  let L := nativeActualChartLocalFiniteLift P w W inf_le_right
  let c : chartRing W := (X.ringCatSheaf.val.map a).hom r
  change L (c • x) = c • L x
  exact map_smul L c x

theorem nativeActualChartLocalFiniteLiftMeet_isSection [DecidableEq I]
    (P : NativeActualChartFreeRetract T U I) (q : M ⟶ T) (w : I → chartSections U M)
    (hw : ∀ i, q.val.app (op U) (w i) = nativeActualChartProjectedFrameVector P U le_rfl i) :
    nativeActualChartLocalFiniteLiftMeet P w ≫ nativeActualMeetCoefficientModuleMap U q =
      𝟙 (nativeActualMeetCoefficientSheaf U T) := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro V
  apply ConcreteCategory.hom_ext
  intro x
  let W := V.unop ⊓ U
  change q.val.app (op W) (nativeActualChartLocalFiniteLift P w W inf_le_right x) = x
  exact nativeActualChartLocalFiniteLift_rightInverse P q w hw W inf_le_right x

#print axioms nativeActualChartLocalFiniteLiftMeetNat
#print axioms nativeActualChartLocalFiniteLiftMeet
#print axioms nativeActualChartLocalFiniteLiftMeet_isSection
end HigherReconstruction.D5ActualAffine
end
