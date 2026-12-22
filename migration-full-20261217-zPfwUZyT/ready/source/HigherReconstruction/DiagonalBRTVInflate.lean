import HigherReconstruction.DiagonalBRTVObjects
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

local notation "R" => Periodic A

/-- Auxiliary graded free module, with zero differential. -/
def Shape.blank (s : Shape) (A : Type v) [CommRing A] : Probe A 0 where
  space := s.idx → Periodic A
  obj :=
    { part := vectors (Pi.basisFun (Periodic A) s.idx) s.w
      D := 0
      homogeneous := fun _ _ _ => Submodule.zero_mem _
      square := fun _ => by rw [zero_smul];rfl }
  frame := { idx := s.idx, b := Pi.basisFun (Periodic A) s.idx, w := s.w, grade := fun _ => rfl }

namespace Factor
variable {f : A} (Q : Factor A f)

def lift : Ar (Q.size.blank A) (Q.size.blank A) 1 :=
  (equiv (Q.size.blank A) (Q.size.blank A) 1).symm ⟨Q.D,Q.odd⟩

theorem lift_read : matrix Q.lift = Q.D :=
  congrArg Subtype.val ((equiv (Q.size.blank A) (Q.size.blank A) 1).apply_symm_apply ⟨Q.D,Q.odd⟩)

theorem lift_square : op (show (1:ℤ)+1=2 by decide) Q.lift Q.lift =
    period (Q.size.blank A) f := by
  classical
  apply injective
  rw [mul,lift_read,period_read]
  exact Q.square

def realize : Probe A (AddMonoidAlgebra.single 1 f) where
  space := (Q.size.blank A).space
  obj :=
    { part := (Q.size.blank A).obj.part
      D := Q.lift.val
      homogeneous := Q.lift.property
      square x := congrArg (fun t : Ar (Q.size.blank A) (Q.size.blank A) 2 => t.val x)
        Q.lift_square }
  frame := { idx := Q.size.idx, b := Pi.basisFun R Q.size.idx, w := Q.size.w, grade := fun _ => rfl }

theorem read_odd : matrix (Z2.odd Q.realize) = Q.D := Q.lift_read

theorem ext {P Q : Factor A f} (s : P.size=Q.size) (h : HEq P.D Q.D) : P=Q := by
  cases P
  cases Q
  cases s
  cases h
  rfl

theorem left : fold Q.realize = Q :=
  ext rfl (heq_of_eq Q.read_odd)

#print axioms lift_square
#print axioms realize
#print axioms left
end Factor

end Z2
end HigherReconstruction.PointRecovery.Morita
end
