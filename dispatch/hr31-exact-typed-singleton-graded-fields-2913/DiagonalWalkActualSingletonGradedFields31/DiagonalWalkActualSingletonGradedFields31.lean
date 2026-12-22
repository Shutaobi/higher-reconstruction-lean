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
set_option autoImplicit false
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

/-- The one class used in every original singleton degree. -/
def actualSingletonClassRep31 (p : ℤ) (c : Cycle B (p+1)) :
    ULift.{s} (H (actualWalkHochschild31 B) (p+1)) :=
  ULift.up (actualWalkClass31 c)

theorem actualSingletonClassRepZero31 (c : Cycle B 0) :
    actualSingletonClassRep31.{u,v,s} U (-1) (zeroUp c) =
      (ULift.up.{s} (actualWalkClass31 c) : ULift.{s} (H (actualWalkHochschild31 B) 0)) := rfl

theorem actualSingletonClassRepUnit31 (P : ActualWalkBracket31 B) :
    (actualWalkModel31.{u,v,0,s} (L:=B) P).groups.one =
      (actualWalkModel31.{u,v,0,s} (L:=B) P).cls (Cycle.fromCenter (strictUnit U)) := by
  change (ULift.up.{s} (actualWalkUnit31 B) : ULift.{s} (H (actualWalkHochschild31 B) 0)) =
    ULift.up.{s} (actualWalkClass31 (Cycle.fromCenter (strictUnit U)))
  exact congrArg (fun c : Cycle B 0 => ULift.up.{s} (actualWalkClass31 c))
    (actualSingletonUnitCycle31 U)

theorem actualSingletonClassRepOnto31 (p : ℤ) :
    Function.Surjective (actualSingletonClassRep31.{u,v,s} U p) := by
  intro x
  obtain ⟨c, hc⟩ := actualWalkClass31_surjective x.down
  exact ⟨c,ULift.ext _ _ hc⟩

theorem actualSingletonClassRepExact31 (p : ℤ) (c d : Cycle B (p+1)) :
    actualSingletonClassRep31.{u,v,s} U p c = actualSingletonClassRep31.{u,v,s} U p d ↔
      Rel (p:=p) c d := by
  constructor
  · intro h
    exact (actualSingletonHomotopyRel31 U c d).mp
      ((actualWalkClass31_eq_iff c d).mp
        (congrArg (fun x : ULift.{s} (H (actualWalkHochschild31 B) (p+1)) => x.down) h))
  · intro h
    exact congrArg (fun x : H (actualWalkHochschild31 B) (p+1) => ULift.up.{s} x)
      ((actualWalkClass31_eq_iff c d).mpr ((actualSingletonHomotopyRel31 U c d).mpr h))

theorem actualSingletonClassRepAdd31 (p : ℤ) (c d e : Cycle B (p+1))
    (h : ∀ {x y : Unit} {n : ℤ} (w : Walk B x y) (h : w.deg+(p+1)=n),
      e.terms w h = c.terms w h + d.terms w h) :
    actualSingletonClassRep31.{u,v,s} U p e =
      actualSingletonClassRep31.{u,v,s} U p c + actualSingletonClassRep31.{u,v,s} U p d :=
  congrArg (fun x : H (actualWalkHochschild31 B) (p+1) => ULift.up.{s} x)
    (actualWalkClass31_add_read c d e h)

theorem actualSingletonClassRepSmul31 (p : ℤ) (a : k) (c d : Cycle B (p+1))
    (h : ∀ {x y : Unit} {n : ℤ} (w : Walk B x y) (h : w.deg+(p+1)=n),
      d.terms w h = a • c.terms w h) :
    actualSingletonClassRep31.{u,v,s} U p d =
      a • actualSingletonClassRep31.{u,v,s} U p c :=
  congrArg (fun x : H (actualWalkHochschild31 B) (p+1) => ULift.up.{s} x)
    (actualWalkClass31_smul_read a c d h)

#print axioms actualSingletonHomotopyRel31
#print axioms actualSingletonUnitCycle31
#print axioms actualSingletonClassRep31
#print axioms actualSingletonClassRepZero31
#print axioms actualSingletonClassRepUnit31
#print axioms actualSingletonClassRepOnto31
#print axioms actualSingletonClassRepExact31
#print axioms actualSingletonClassRepAdd31
#print axioms actualSingletonClassRepSmul31
end HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
end
