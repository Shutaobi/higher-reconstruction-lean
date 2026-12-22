import HigherReconstruction.DiagonalWalkActualSingletonFixedProjections31

/-! Lift only the already verified representative facts into the
already verified fixed-model projections. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
open PointRecovery.Morita PointRecovery.Morita.Table PointRecovery.Morita.Table.Walk
open PointRecovery.Morita.Hoch DiagonalClasses DiagonalTower
universe u v s
variable {k : Type u} [Field k]
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 145000

theorem actualSingletonFixedOnto31 (A : DiagonalDGA.Algebra.{u,max u v} k)
    (law : ActualWalkBracket31 (Table.single A)) (p : ℤ) :
    Function.Surjective (actualSingletonClassAtFixedModel31.{u,v,s} A law p) := by
  intro x
  obtain ⟨c,hc⟩ :=
    actualSingletonClassRepOnto31.{u,v,s} A p
      (show ULift.{s} (H (actualWalkHochschild31 (Table.single A)) (p+1)) from x)
  refine ⟨c,?_⟩
  rw [actualSingletonClassAtFixedModel_read31]
  exact hc

theorem actualSingletonFixedExact31 (A : DiagonalDGA.Algebra.{u,max u v} k)
    (law : ActualWalkBracket31 (Table.single A)) (p : ℤ) (c d : Cycle (Table.single A) (p+1)) :
    actualSingletonClassAtFixedModel31.{u,v,s} A law p c =
      actualSingletonClassAtFixedModel31.{u,v,s} A law p d ↔ Rel (p:=p) c d := by
  rw [actualSingletonClassAtFixedModel_read31, actualSingletonClassAtFixedModel_read31]
  exact actualSingletonClassRepExact31.{u,v,s} A p c d

theorem actualSingletonFixedAdd31 (A : DiagonalDGA.Algebra.{u,max u v} k)
    (law : ActualWalkBracket31 (Table.single A)) (p : ℤ) (c d e : Cycle (Table.single A) (p+1))
    (h : ∀ {x y : Unit} {n : ℤ} (w : Walk (Table.single A) x y) (hw : w.deg+(p+1)=n),
      e.terms w hw = c.terms w hw + d.terms w hw) :
    actualSingletonClassAtFixedModel31.{u,v,s} A law p e =
      actualSingletonClassAtFixedModel31.{u,v,s} A law p c +
      actualSingletonClassAtFixedModel31.{u,v,s} A law p d := by
  simp only [actualSingletonClassAtFixedModel_read31]
  exact actualSingletonClassRepAdd31.{u,v,s} A p c d e (@h)

theorem actualSingletonFixedSmul31 (A : DiagonalDGA.Algebra.{u,max u v} k)
    (law : ActualWalkBracket31 (Table.single A)) (p : ℤ) (a : k) (c d : Cycle (Table.single A) (p+1))
    (h : ∀ {x y : Unit} {n : ℤ} (w : Walk (Table.single A) x y) (hw : w.deg+(p+1)=n),
      d.terms w hw = a • c.terms w hw) :
    actualSingletonClassAtFixedModel31.{u,v,s} A law p d =
      a • actualSingletonClassAtFixedModel31.{u,v,s} A law p c := by
  simp only [actualSingletonClassAtFixedModel_read31]
  exact actualSingletonClassRepSmul31.{u,v,s} A p a c d (@h)

#print axioms actualSingletonFixedOnto31
#print axioms actualSingletonFixedExact31
#print axioms actualSingletonFixedAdd31
#print axioms actualSingletonFixedSmul31
end HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
end
