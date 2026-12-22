import HigherReconstruction.DiagonalWalkBoundaryQuotient
import HigherReconstruction.DiagonalSignedExact

/-! # The native one-object quotient is the actual coderivation quotient

The all-object coboundary relation and the signed one-object relation
have the same witnesses and signs. No chosen ambient presentation is
used in this target identification. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed

open BarTriangular BarCoderivation BarMarked
open PointRecovery.Morita PointRecovery.Morita.Table
open PointRecovery.Morita.Table.Walk

universe u v
variable {k : Type u} {A : Type v} [Field k]
  {g : A → ℤ} {D : RawDG k g}
  {U : DiagonalDGA.Algebra.{u,max u v} k} (N : Frame D U)
  {p : ℤ}

set_option maxHeartbeats 550000

def nativeBar (p : ℤ) : WalkHH (Table.single U) p → D.bar.HH p :=
  Quotient.lift
    (fun c : Walk.Cycle (Table.single U) (p+1) => D.bar.cls p (toBar N c))
    (fun c e h => (quotient_iff N (p:=p) c e).mpr h)

theorem nativeBar_cls (c : Walk.Cycle (Table.single U) (p+1)) :
    nativeBar N p (classAt (p:=p) c) = D.bar.cls p (toBar N c) := rfl

theorem nativeBar_bijective (p : ℤ) : Function.Bijective (nativeBar N p) := by
  constructor
  · intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro c e h
    apply (classAt_eq (p:=p)).mpr
    exact (quotient_iff N (p:=p) c e).mp h
  · intro v
    obtain ⟨z, rfl⟩ := D.bar.cls_surjective p v
    refine ⟨classAt (p:=p) (toWalk N z), ?_⟩
    rw [nativeBar_cls]
    exact congrArg (fun b => D.bar.cls p b) ((Signed.cycles N p).right_inv z)

def nativeBarEquiv (p : ℤ) : WalkHH (Table.single U) p ≃ D.bar.HH p :=
  Equiv.ofBijective (nativeBar N p) (nativeBar_bijective N p)

theorem nativeBarEquiv_cls (c : Walk.Cycle (Table.single U) (p+1)) :
    nativeBarEquiv N p (classAt (p:=p) c) = D.bar.cls p (toBar N c) := rfl

#print axioms nativeBar_cls
#print axioms nativeBar_bijective
#print axioms nativeBarEquiv_cls
end HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
end
