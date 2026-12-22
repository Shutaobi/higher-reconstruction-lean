import HigherReconstruction.DiagonalWalkActualSingletonGraded31

/-! Coordinates in the specified original Frame, on the actual
singleton model. No change of frame or of the marked class is used.
The map is forced in every degree by its literal closed-word readback. -/

noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
open BarTriangular BarCoderivation
open DiagonalTower DiagonalDGA
open PointRecovery.Morita PointRecovery.Morita.Table.Walk PointRecovery.Morita.Hoch
open DiagonalClasses
universe u v s
variable {k : Type u} [Field k] {A : Type v} {g : A → ℤ} {D : RawDG k g}
variable {U : DiagonalDGA.Algebra.{u,max u v} k}
variable (N : Frame D U) (P : ActualWalkBracket31 (Table.single U))
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 148000

def actualSingletonCoordinatesOn31 :
    MonoObject.Coordinates (actualWalkModel31.{u,v,0,s} P) N :=
  Graded.coordinates N (actualSingletonGraded31.{u,v,s} U P)
    (actualSingletonGerstenhaber31.{u,v,s} U P)

theorem actualSingletonCoordinatesOn_read31 (p : ℤ) (c : Cycle (Table.single U) (p+1)) :
    (actualSingletonCoordinatesOn31.{u,v,s} N P).side p (ULift.up.{s} (actualWalkClass31 c)) =
      D.bar.cls p (toBar N c) :=
  Graded.side_cls N (actualSingletonGraded31.{u,v,s} U P) c

theorem actualSingletonCoordinatesOn_readZero31 (c : Cycle (Table.single U) 0) :
    (actualSingletonCoordinatesOn31.{u,v,s} N P).side (-1) (ULift.up.{s} (actualWalkClass31 c)) =
      D.bar.cls (-1) (MonoObject.symbolAt N c) :=
  Graded.side_zero N (actualSingletonGraded31.{u,v,s} U P) c

theorem actualSingletonCoordinatesOn_unique31
    (R : ∀ p : ℤ, (actualWalkModel31.{u,v,0,s} P).groups.X p →ₗ[k] D.bar.HH p)
    (h : ∀ (p : ℤ) (c : Cycle (Table.single U) (p+1)),
      R p (ULift.up.{s} (actualWalkClass31 c))=D.bar.cls p (toBar N c)) :
    ∀ p : ℤ, R p=((actualSingletonCoordinatesOn31.{u,v,s} N P).side p).toLinearMap := by
  intro p
  apply LinearMap.ext
  intro x
  obtain ⟨c,hc⟩ := (actualSingletonGraded31.{u,v,s} U P).onto p x
  change ULift.up.{s} (actualWalkClass31 c)=x at hc
  rw [←hc]
  exact (h p c).trans (actualSingletonCoordinatesOn_read31 N P p c).symm

#print axioms actualSingletonCoordinatesOn31
#print axioms actualSingletonCoordinatesOn_read31
#print axioms actualSingletonCoordinatesOn_readZero31
#print axioms actualSingletonCoordinatesOn_unique31
end HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
end
