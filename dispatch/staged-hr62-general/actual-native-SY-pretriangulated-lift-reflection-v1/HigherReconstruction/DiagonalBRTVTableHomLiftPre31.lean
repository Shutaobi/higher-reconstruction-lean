import HigherReconstruction.DiagonalBRTVTableHomLiftGradedOps31
import HigherReconstruction.DiagonalBRTVTableHomLiftTest31
import HigherReconstruction.DiagonalBRTVAdmitShift

/-! Reflect pretriangulatedness from the literal Hom universe lift,
using the same labels. Closeness and represented cone tests are
reflected at the chain level, and integral shift witnesses at actual
graded cohomology. No dg equivalence between different universes is
introduced. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.TableHomLift31
universe u v w
variable {k : Type u} [Field k] {O : Type w} (T : Table.{u,v,w} k O)

theorem cones_of_liftTable31 (h : (liftTable T).Cones) : T.Cones := by
  intro A B f
  let f' : (liftTable T).ZMap A B 0 := upCycleGrade31 (T.hom A B) 0 f
  obtain ⟨C,c,hf,hc⟩ := h A B f'
  have hd : (downTest31 c).f = f := by
    apply Subtype.ext
    exact congrArg (fun z : (liftTable T).ZMap A B 0 => z.val.down) hf
  exact ⟨C,downTest31 c,hd,downTest_represents31 c hc⟩

theorem shifts_of_liftTable31 (h : (liftTable T).Shifts) : T.Shifts := by
  intro X n
  obtain ⟨Y,a,b,h₁,h₂⟩ := h X n
  obtain ⟨a',ha⟩ := (liftHGradeEquiv31 (T.hom Y X) n).surjective a
  obtain ⟨b',hb⟩ := (liftHGradeEquiv31 (T.hom X Y) (-n)).surjective b
  refine ⟨Y,a',b',?_,?_⟩
  · apply (liftHGradeEquiv31 (T.hom Y Y) 0).injective
    rw [liftHGrade_comp31,hb,ha,liftHGrade_ident31]
    exact h₁
  · apply (liftHGradeEquiv31 (T.hom X X) 0).injective
    rw [liftHGrade_comp31,ha,hb,liftHGrade_ident31]
    exact h₂

theorem pretriangulated_of_liftTable31 (h : (liftTable T).Pretriangulated) : T.Pretriangulated :=
  ⟨shifts_of_liftTable31 T h.1,cones_of_liftTable31 T h.2⟩

#print axioms cones_of_liftTable31
#print axioms shifts_of_liftTable31
#print axioms pretriangulated_of_liftTable31
end HigherReconstruction.PointRecovery.Morita.TableHomLift31
end
