import HigherReconstruction.DiagonalWalkActualStandardPanelsAtMax31
import HigherReconstruction.DiagonalWalkActualSingletonGraded31
import HigherReconstruction.DiagonalSignedStandard

/-! Grade and bracket of the exact Panels.small, using its independently
read literal model and no supplied substitute for Hochschild groups. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Hoch
open Table.Walk DiagonalDGA
open Characteristic.DiagonalBar.Paint.Signed
universe u v w
variable {k : Type u} [Field k]
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 155000

theorem singletonGerstenhaber_modelEq31 {U : DiagonalDGA.Algebra.{u,max u v} k}
    {P Q : Model.{u,max u v,0,w} (Table.single U)} (e : P=Q)
    (G : Graded.{u,max u v,w} (k:=k) (U:=U) Q) (h : G.Gerstenhaber) :
    (cast (congrArg (fun M : Model.{u,max u v,0,w} (Table.single U) =>
      Graded.{u,max u v,w} (k:=k) (U:=U) M) e.symm) G).Gerstenhaber := by
  cases e
  exact h

variable (Bs : ∀ C : Category.{u,max u v,0} k, ActualWalkBracket31 C.dg)
  (Bl : ∀ C : Category.{u,max u v,w} k, ActualWalkBracket31 C.dg)
  (Ks : LiteralKellerSameSize31.{u,v,0} k) (Kl : LiteralKellerSameSize31.{u,v,w} k)
  (Ka : LiteralKellerAcrossRight31.{u,v,w} k) (U : DiagonalDGA.Algebra.{u,max u v} k)

def actualWalkStandardGradeAtMax31 :
    Graded.{u,max u v,w} (k:=k) (U:=U)
      ((actualWalkPanelsAtMax31.{u,v,w} Bs Bl Ks Kl Ka).small.atCat (solo U)) :=
  cast (congrArg (fun M : Model.{u,max u v,0,w} (Table.single U) =>
    Graded.{u,max u v,w} (k:=k) (U:=U) M)
    (actualWalkPanelsAtMax31_smallModel31.{u,v,w} Bs Bl Ks Kl Ka (solo U)).symm)
    (actualSingletonGraded31.{u,max u v,w} U (actualWalkBracketAtMax31.{u,v,0} (Bs (solo U))))

theorem actualWalkStandardBracketAtMax31 :
    (actualWalkStandardGradeAtMax31.{u,v,w} Bs Bl Ks Kl Ka U).Gerstenhaber := by
  exact singletonGerstenhaber_modelEq31.{u,v,w}
    (actualWalkPanelsAtMax31_smallModel31.{u,v,w} Bs Bl Ks Kl Ka (solo U))
    (actualSingletonGraded31.{u,max u v,w} U (actualWalkBracketAtMax31.{u,v,0} (Bs (solo U))))
    (actualSingletonGerstenhaber31.{u,max u v,w} U (actualWalkBracketAtMax31.{u,v,0} (Bs (solo U))))

#print axioms singletonGerstenhaber_modelEq31
#print axioms actualWalkStandardGradeAtMax31
#print axioms actualWalkStandardBracketAtMax31
end HigherReconstruction.PointRecovery.Morita.Hoch
end
