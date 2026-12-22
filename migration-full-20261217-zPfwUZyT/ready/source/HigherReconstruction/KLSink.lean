import HigherReconstruction.KLClass
import HigherReconstruction.DiagonalPeriodMatch

/-! The dg enhancement arrow recovers the same degree-zero label, via its actual cohomology identification. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Assemble
open DiagonalTower DiagonalWeights DiagonalDGA HHPrimitive HHBarMap HHBarMap.DGSide BarCoderivation
open scoped DirectSum
universe u v
set_option maxHeartbeats 1000000
set_option maxRecDepth 5800
set_option synthInstance.maxHeartbeats 130000
variable {k : Type u} [Field k] (A : DiagonalDGA.Algebra.{u,u} k) {i j l n : ℤ}

open Periodic
open DiagonalClasses (exacts)

variable (Y : Cat.World.{u,v} k) (y : Y.O)

theorem evaluated_read (x : Y.enhancement.dg.Hom y y 0) :
    Y.B.cohom y y 0 (((evaluated Y y).edge (evaluated_test Y y)).equiv 0
      (toClass (Y.enhancement.dg.atLabel y) 0 x)) = Y.B.zeroClass y y x := by
  obtain ⟨x,rfl⟩ := (exacts _ _).mkQ_surjective x
  exact congrArg (Y.B.cohom y y 0) (sheet_class (evaluated Y y) (evaluated_test Y y)
    x (Y.B.chain.unpack y y 0 x) rfl)

#print axioms evaluated_read

end HigherReconstruction.PointRecovery.Morita.Assemble
