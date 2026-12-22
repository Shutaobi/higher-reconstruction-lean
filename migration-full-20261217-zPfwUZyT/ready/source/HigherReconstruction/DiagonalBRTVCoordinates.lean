import HigherReconstruction.DiagonalBRTVInflate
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

variable {f : A} {X Y Z : Probe A (AddMonoidAlgebra.single 1 f)}

abbrev lift (X : Probe A (AddMonoidAlgebra.single 1 f)) := (fold X).realize

/-- Coefficientwise change of homogeneous bases, induced by the
literal parity-coordinate equivalence, in each integral degree. -/
def replaceAr (X Y : Probe A (AddMonoidAlgebra.single 1 f)) (n : ℤ) :
    Ar X Y n ≃ₗ[A] Ar (lift X) (lift Y) n :=
  (equiv X Y n).trans (equiv (lift X) (lift Y) n).symm

theorem change_read (x : Ar X Y n) : matrix (replaceAr X Y n x) = matrix x :=
  congrArg Subtype.val ((equiv (lift X) (lift Y) n).apply_symm_apply (equiv X Y n x))

theorem change_mul (e : n+m=r) (x : Ar Y Z n) (y : Ar X Y m) :
    replaceAr X Z r (op e x y) = op e (replaceAr Y Z n x) (replaceAr X Y m y) := by
  apply injective
  rw [change_read,mul,mul,change_read,change_read]

theorem change_id (X : Probe A (AddMonoidAlgebra.single 1 f)) :
    replaceAr X X 0 (idP X) = idP (lift X) := by
  classical
  apply injective
  rw [change_read,identity,identity]

theorem change_D (X : Probe A (AddMonoidAlgebra.single 1 f)) :
    replaceAr X X 1 (odd X) = odd (lift X) := by
  apply injective
  rw [change_read]
  exact (fold X).read_odd.symm

theorem change_d (x : Ar X Y n) :
    (H (lift X) (lift Y)).d n (replaceAr X Y n x) = replaceAr X Y (n+1) ((H X Y).d n x) := by
  apply injective
  rw [differential,change_read,change_read,differential,← change_D,← change_D,
    change_read,change_read]

#print axioms change_mul
#print axioms change_id
#print axioms change_d

end Z2
end HigherReconstruction.PointRecovery.Morita
end
