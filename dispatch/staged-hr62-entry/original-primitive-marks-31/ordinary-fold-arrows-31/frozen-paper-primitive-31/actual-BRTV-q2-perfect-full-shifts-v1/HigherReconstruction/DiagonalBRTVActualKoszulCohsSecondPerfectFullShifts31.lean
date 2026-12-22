import HigherReconstruction.DiagonalBRTVNativePerfectProjectiveShiftLabel31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsDrinfeldLiftShifts31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsProjectiveShiftCycles31

/-! The actual integral projective shift remains in the exact
second perfect full subcategory. Its two original signed classes
pass through the Hom lift and same Q₁ ingress, without an h₁ or h₂. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian BoundedCoh KoszulBounded31 PointRecovery.Morita
open TableHomLift31 (liftTable liftHGradeEquiv31 liftHGrade_comp31 liftHGrade_ident31)
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
variable (Q₁ : ActualKoszulCohsFirstDrinfeldLiftModel31 F)

theorem actualKoszulCohsSecondPerfectFullShifts31 :
    (Q₁.dg.full
      (fun A : Subtype (nativeKoszulPerfectProjectiveLabel31 s) => A.val)).Shifts := by
  intro A n
  let L := actualKoszulFiniteProjectiveCohsTable31 F
  let Z := actualKoszulCohsProjectiveShift31 A.val n
  have hZ : nativeKoszulPerfectProjectiveLabel31 s Z :=
    nativeKoszulPerfectProjectiveLabel_shift31 s n A.property
  obtain ⟨a,b,ha,hb⟩ := actualKoszulCohsProjectiveShift_has31 A.val n
  have hL : (liftTable L).Shift Z A.val n := by
    refine ⟨liftHGradeEquiv31 (L.hom Z A.val) n a,liftHGradeEquiv31 (L.hom A.val Z) (-n) b,?_,?_⟩
    · rw [← liftHGrade_comp31 L,ha,liftHGrade_ident31 L]
    · rw [← liftHGrade_comp31 L,hb,liftHGrade_ident31 L]
  exact ⟨⟨Z,hZ⟩,Q₁.ingress.imageShift31 hL⟩

#print axioms actualKoszulCohsSecondPerfectFullShifts31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
