import HigherReconstruction.DiagonalWalkActualBracketRestriction31
import HigherReconstruction.DiagonalWalkModel
import Mathlib.Algebra.Module.ULift

/-! A Hoch.Model on the actual ordinary cohomology of the signed full
Walk complex. Its degree-zero representatives and coboundaries are
the existing ones. The sole extra input is the precise actual brace
class law, not an independently supplied cochain complex. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Hoch
open Table.Walk DiagonalClasses DiagonalTower
universe u v w s
variable {k : Type u} [Field k] {S : Type w}
variable {L : Table.{u,max u v,w} k S} (P : ActualWalkBracket31 L)
set_option maxHeartbeats 940000
set_option synthInstance.maxHeartbeats 135000

def actualWalkValues31 : Values.{u,max u v w s} k where
  X p := ULift.{s} (H (actualWalkHochschild31 L) (p+1))
  add _ := inferInstance
  mod _ := inferInstance
  one := ULift.up.{s} ((show (0:ℤ)=(-1+1) from by decide) ▸ actualWalkUnit31 L)
  bracket p q x y := ULift.up.{s} (P.run p q x.down y.down)

def actualWalkModel31 : Model.{u,max u v,w,s} L where
  groups := actualWalkValues31.{u,v,w,s} P
  cls c := ULift.up.{s} (actualWalkClass31 c)
  onto a := by
    obtain ⟨c,hc⟩ := actualWalkClass31_surjective a.down
    exact ⟨c,ULift.ext _ _ hc⟩
  exactness c d := ⟨fun h => (actualWalkClass31_degreeZero c d).mp
      (congrArg (fun x : ULift.{s} (H (actualWalkHochschild31 L) 0) => x.down) h),
    fun h => congrArg (fun x : H (actualWalkHochschild31 L) 0 => ULift.up.{s} x)
      ((actualWalkClass31_degreeZero c d).mpr h)⟩

#print axioms actualWalkValues31
#print axioms actualWalkModel31
end HigherReconstruction.PointRecovery.Morita.Hoch
end
