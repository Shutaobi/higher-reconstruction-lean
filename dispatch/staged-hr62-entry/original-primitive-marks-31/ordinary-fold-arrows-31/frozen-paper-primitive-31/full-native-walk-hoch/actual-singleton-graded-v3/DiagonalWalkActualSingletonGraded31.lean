import HigherReconstruction.DiagonalWalkActualModel31
import HigherReconstruction.DiagonalWalkActualClassLinear31
import HigherReconstruction.DiagonalWalkNativeLowenRegrade31
import HigherReconstruction.DiagonalSignedCoordinates

/-! The graded singleton and its Gerstenhaber convention in the same
actual panels model, rather than an independently chosen HH complex. -/

noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
open PointRecovery.Morita PointRecovery.Morita.Table PointRecovery.Morita.Table.Walk
open PointRecovery.Morita.Hoch DiagonalClasses DiagonalTower
open MonoObject (strictUnit)
universe u v s
variable {k : Type u} [Field k]
variable (U : DiagonalDGA.Algebra.{u,max u v} k)
local notation "B" => (Table.single U)
variable {p r t n : ℤ}
set_option maxHeartbeats 1380000
set_option synthInstance.maxHeartbeats 145000

theorem nativeTermsRegrade_rhs31 (e : r=t) (f : TermsAt B r) {x y : Unit}
    (w : Walk B x y) (h : w.deg+t+1=n) :
    rhs (nativeTermsRegrade31 e f) w h=rhs f w (by omega) := by
  subst t
  rfl

theorem actualSingletonHomotopyRel31 (c d : Cycle B (p+1)) : HomotopyAt31 c d ↔ Rel c d := by
  constructor
  · rintro ⟨f,hf,Hf⟩
    have E : p=p-1+1 := by omega
    let g : TermsAt B (p-1+1) := fun w h => nativeTermsRegrade31 E f w h
    have hg : Multilinear g := by
      intro x y z d q n v w h
      exact nativeTermsRegrade_multilinear31 E (f:=f) hf v w h
    refine ⟨g,@hg,?_⟩
    intro x y n w h
    have h' : w.deg+p=n := by omega
    exact (Hf w h').trans (congrArg₂ (·-·) rfl
      (nativeTermsRegrade_rhs31 U E f w (congrArg (·+1) h)).symm)
  · rintro ⟨f,hf,Hf⟩
    have E : p-1+1=p := by omega
    let g : TermsAt B p := fun w h => nativeTermsRegrade31 E f w h
    have hg : Multilinear g := by
      intro x y z d q n v w h
      exact nativeTermsRegrade_multilinear31 E (f:=f) hf v w h
    refine ⟨g,@hg,?_⟩
    intro x y n w h
    have h' : w.deg+(p-1+1)=n := by omega
    exact (Hf w h').trans (congrArg₂ (·-·) rfl
      (nativeTermsRegrade_rhs31 U E f w (congrArg (·+1) h)).symm)

theorem actualSingletonUnitCycle31 :
    actualWalkUnitCycle31 B=Cycle.fromCenter (strictUnit U) := by
  rfl

variable (P : ActualWalkBracket31 B)

def actualSingletonGraded31 :
    Graded.{u,v,s} (k:=k) (U:=U)
      (actualWalkModel31.{u,v,0,s} (L:=B) P) where
  classOf _ c := ULift.up.{s} (actualWalkClass31 c)
  zero _ := rfl
  unit := by
    have E : actualWalkUnit31 B=actualWalkClass31 (Cycle.fromCenter (strictUnit U)) :=
      congrArg (fun c : Cycle B 0 => actualWalkClass31 c) (actualSingletonUnitCycle31 U)
    exact congrArg (fun a : H (actualWalkHochschild31 B) 0 =>
      ULift.up.{s} ((show (0:ℤ)=(-1+1) from by decide) ▸ a)) E
  onto _ a := by
    obtain ⟨c,hc⟩ := actualWalkClass31_surjective a.down
    exact ⟨c,ULift.ext _ _ hc⟩
  exactness p c d := by
    rw [← actualSingletonHomotopyRel31 U,← actualWalkClass31_eq_iff c d]
    exact ⟨fun h => congrArg ULift.down h,fun h => congrArg ULift.up h⟩
  add _ c d e h := congrArg (fun a => ULift.up.{s} a) (actualWalkClass31_add_read c d e h)
  smul _ a c d h := congrArg (fun a => ULift.up.{s} a) (actualWalkClass31_smul_read a c d h)

theorem actualSingletonGerstenhaber31 : (actualSingletonGraded31.{u,v,s} U P).Gerstenhaber := by
  intro p q c d e h
  exact congrArg (fun a => ULift.up.{s} a) (P.class_of c d e h)

#print axioms actualSingletonHomotopyRel31
#print axioms actualSingletonUnitCycle31
#print axioms actualSingletonGraded31
#print axioms actualSingletonGerstenhaber31
end HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
end
