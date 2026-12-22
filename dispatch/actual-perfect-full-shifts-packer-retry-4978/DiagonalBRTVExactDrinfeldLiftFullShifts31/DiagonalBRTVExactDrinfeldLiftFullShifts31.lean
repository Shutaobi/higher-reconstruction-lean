import HigherReconstruction.DiagonalBRTVTableHomLiftGradedOps31
import HigherReconstruction.DiagonalBRTVStrictConeFunctorPreservesShifts31

/-! Keep the particular shifted object packed in the exact full
subcategory. Apply Hom-up and the actual ingress while the two
tables and label types remain abstract. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.TableHomLift31
universe u v w t
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
variable {Acy P : S → Prop}

theorem exactDrinfeldLift_fullShifts_of_labels31
    (Q : Table.ExactDrinfeldFreeModel31.{u,v+1,w,t} (liftTable L) Acy)
    (shiftLabel : S → ℤ → S)
    (hP : ∀ (A : Subtype P) (n : ℤ), P (shiftLabel A.val n))
    (hS : ∀ (A : S) (n : ℤ), L.Shift (shiftLabel A n) A n) :
    (Q.dg.full (fun A : Subtype P => A.val)).Shifts := by
  intro A n
  let B : Subtype P := ⟨shiftLabel A.val n,hP A n⟩
  have hL : L.Shift B.val A.val n := hS A.val n
  obtain ⟨a,b,ha,hb⟩ := hL
  have hU : (liftTable L).Shift B.val A.val n := by
    refine ⟨liftHGradeEquiv31 (L.hom B.val A.val) n a,
      liftHGradeEquiv31 (L.hom A.val B.val) (-n) b,?_,?_⟩
    · rw [← liftHGrade_comp31 L,ha,liftHGrade_ident31 L]
    · rw [← liftHGrade_comp31 L,hb,liftHGrade_ident31 L]
  have hQ : Q.dg.Shift B.val A.val n := Q.ingress.imageShift31 hU
  obtain ⟨a',b',ha',hb'⟩ := hQ
  exact ⟨B,a',b',ha',hb'⟩

#print axioms exactDrinfeldLift_fullShifts_of_labels31
end HigherReconstruction.PointRecovery.Morita.TableHomLift31
end
