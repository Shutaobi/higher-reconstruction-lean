import HigherReconstruction.DiagonalBRTVTableHomLiftGrade31
import HigherReconstruction.DiagonalMoritaCompose

/-! The checked Hom universe lift preserves the actual cohomology
product in all grades and the actual identity. The old product is not
changed or compared by an arbitrary objectwise equivalence. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.TableHomLift31
open DiagonalClasses (cls exacts)
universe u v w
variable {k : Type u} [Field k] {O : Type w} (T : Table.{u,v,w} k O)

theorem liftHGrade_comp31 {A B C : O} {p q n : ℤ} (e : p+q=n)
    (x : T.Hom B C p) (y : T.Hom A B q) :
    liftHGradeEquiv31 (T.hom A C) n (T.comp e x y) =
      (liftTable T).comp e (liftHGradeEquiv31 (T.hom B C) p x)
        (liftHGradeEquiv31 (T.hom A B) q y) := by
  obtain ⟨f,hf⟩ := (exacts (T.hom B C) p).mkQ_surjective x
  obtain ⟨g,hg⟩ := (exacts (T.hom A B) q).mkQ_surjective y
  have hf' : cls (T.hom B C) p f = x := hf
  have hg' : cls (T.hom A B) q g = y := hg
  rw [← hf', ← hg',T.comp_cls,liftHGradeEquiv31_cls,liftHGradeEquiv31_cls,
    liftHGradeEquiv31_cls]
  let fu : (liftTable T).ZMap B C p := upCycleGrade31 (T.hom B C) p f
  let gu : (liftTable T).ZMap A B q := upCycleGrade31 (T.hom A B) q g
  have hz : (upCycleGrade31 (T.hom A C) n (T.zcomp e f g) : (liftTable T).ZMap A C n) =
      (liftTable T).zcomp e fu gu := Subtype.ext (liftTable_m_up T e f.val g.val).symm
  have hcomp := (liftTable T).comp_cls e fu gu
  exact (congrArg (cls ((liftTable T).hom A C) n) hz).trans hcomp.symm

theorem liftHGrade_ident31 (A : O) :
    liftHGradeEquiv31 (T.hom A A) 0 (T.ident A) = (liftTable T).ident A := by
  change liftHGradeEquiv31 (T.hom A A) 0 (cls (T.hom A A) 0 ⟨T.id A,T.closed A⟩) = _
  rw [liftHGradeEquiv31_cls]
  apply congrArg (cls ((liftTable T).hom A A) 0)
  apply Subtype.ext
  exact (liftTable_id_up T A).symm

#print axioms liftHGrade_comp31
#print axioms liftHGrade_ident31
end HigherReconstruction.PointRecovery.Morita.TableHomLift31
end
