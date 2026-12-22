import HigherReconstruction.DiagonalBRTVMatrixDG
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts onCycles onH onH_bij onH_cls)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {i j n : ℤ}
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
universe z
variable {J : Type z}



namespace Z2
open DiagonalRect LaurentEvaluateOne
variable {A : Type v} [CommRing A] {p : Periodic A}
    {U V W : Probe A p} {r m : ℤ}
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 150000

def period (U : Probe A p) (f : A) : Ar U U 2 :=
  ⟨(AddMonoidAlgebra.single 1 f : Periodic A) • LinearMap.id,by
    intro n x h
    have q := Fold.periodic U n 1 f ⟨x,h⟩
    rw [show 2*1+n=n+2 by omega] at q
    exact q⟩

theorem period_read (U : Probe A p) [DecidableEq U.frame.idx] (f : A) :
    matrix (period U f) = f • (1 : Matrix U.frame.idx U.frame.idx A) := by
  ext a b
  rw [value,Matrix.smul_apply,← identity,value]
  change evalOne A (U.frame.b.repr
    ((AddMonoidAlgebra.single 1 f : Periodic A) • U.frame.b b) a) =
      f • evalOne A (U.frame.b.repr (U.frame.b b) a)
  rw [map_smul,Finsupp.smul_apply,smul_eq_mul,map_mul,evalOne_single,smul_eq_mul]

open scoped Classical in
/-- The affine finite-matrix model: only weights modulo 2 matter,
and the odd matrix has ordinary square f·I. -/
structure Factor (A : Type v) [CommRing A] (f : A) where
  size : Shape
  D : Matrix size.idx size.idx A
  odd : D ∈ size.entries size A 1
  square : D*D = f • (1 : Matrix size.idx size.idx A)

variable {f : A} (Y : Probe A (AddMonoidAlgebra.single 1 f))

def fold : Factor A f := by
  classical
  refine ⟨shape Y,matrix (odd Y),grade _,?_⟩
  change matrix (odd Y)*matrix (odd Y) = f • (1 : Matrix Y.frame.idx Y.frame.idx A)
  rw [← mul (show (1:ℤ)+1=2 by decide),← period_read]
  exact congrArg matrix (Subtype.ext (LinearMap.ext Y.obj.square))

#print axioms period_read
#print axioms fold

end Z2
end HigherReconstruction.PointRecovery.Morita
end
