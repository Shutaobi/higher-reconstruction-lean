import HigherReconstruction.DiagonalBRTVTableHomLiftHZero31

/-! Exact three concrete Hom maps after a Hom-universe lift,
read on the same closed vectors before quotienting. The theorem
only sees typed chain maps, not a nested categorical functor. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.TableHomLift31
open DiagonalTower (Cochain Chain)
open DiagonalClasses (cycles cls onH onH_cls)
universe u v
variable {k : Type u} [Field k]
variable {A A' : Cochain.{u,v} k} {B C D : Cochain.{u,v+1} k}

theorem nestedLiftedHZeroClass31
    (J₁ : Chain (liftCochain A) B) (J₂ : Chain B C) (J₃ : Chain C D)
    (J : Chain (liftCochain A') D) (x : cycles A 0) (y : cycles A' 0)
    (h : J₃.app 0 (J₂.app 0 (J₁.app 0 (ULift.up x.val))) = J.app 0 (ULift.up y.val)) :
    onH J₃ 0 (onH J₂ 0 (onH J₁ 0 (liftHGradeEquiv31 A 0 (cls A 0 x)))) =
      onH J 0 (liftHGradeEquiv31 A' 0 (cls A' 0 y)) := by
  simp only [liftHGradeEquiv31_cls,onH_cls]
  exact congrArg (cls D 0) (Subtype.ext h)

#print axioms nestedLiftedHZeroClass31
end HigherReconstruction.PointRecovery.Morita.TableHomLift31
end
