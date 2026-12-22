import HigherReconstruction.DiagonalBRTVMatrix
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts onCycles onH onH_bij onH_cls)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {i j n : ℤ}
set_option maxHeartbeats 720000
set_option synthInstance.maxHeartbeats 100000


open DiagonalTriangle
set_option maxRecDepth 3600

namespace Slice
variable {A : Type v} [CommRing A] {p : Periodic A} (φ : k →+* A)
    {U V X Y Z T : Probe A p}
open ConeTransport

namespace FromTest
variable {φ}
variable (c : (factors p φ).dg.Test X V Z)

abbrev f : Ar X V 0 := c.f.val
abbrev leg : Ar V Z 0 := c.i.val
abbrev h : Ar X Z (-1) := c.h

theorem commute {P Q : Probe A p} (a : Ar P Q 0)
    (da : (H P Q).d 0 a = 0) (x : P.space) :
    Q.obj.D (a.val x) = a.val (P.obj.D x) := by
  have e := congrArg (fun z : Ar P Q 1 => z.val x) da
  dsimp only at e
  rw [hom_apply] at e
  exact sub_eq_zero.mp e

theorem null (x : X.space) :
    Z.obj.D ((h c).val x) + (h c).val (X.obj.D x) = (leg c).val ((f c).val x) := by
  have d : (H X Z).d (-1) (h c) = op (zero_add 0) (leg c) (f c) := c.dh
  have e := congrArg (fun z : Ar X Z 0 => z.val x) d
  dsimp only at e
  rw [hom_apply,twist,if_neg (by decide),sub_neg_eq_add] at e
  exact e

def ext : Cones.Extension (X.shift 1) V where
  f := (f c).val
  grade n x hx := by
    have g := (f c).property (n+1) x hx
    rw [add_zero] at g
    exact g
  anti x := by
    change (f c).val ((twist 1 X.obj.D) x) + V.obj.D ((f c).val x) = 0
    rw [DiagonalDual.twist_apply,twist,if_neg (by decide),map_neg,
      commute (f c) c.f.property,neg_add_cancel]

def arrow : Ar (ext c).join Z 0 :=
  ⟨(h c).val.coprod (leg c).val,by
    intro n x hx
    rw [add_zero]
    have a := (h c).property (n+1) x.1 hx.1
    have b := (leg c).property n x.2 hx.2
    rw [show n+1 + -1=n by omega] at a
    rw [add_zero] at b
    exact Submodule.add_mem _ a b⟩

theorem closed : (H (ext c).join Z).d 0 (arrow c) = 0 := by
  apply Subtype.ext
  apply LinearMap.ext
  rintro ⟨x,y⟩
  rw [hom_apply]
  apply sub_eq_zero.mpr
  change Z.obj.D ((h c).val x+(leg c).val y) =
    (h c).val ((twist 1 X.obj.D) x) + (leg c).val ((f c).val x + V.obj.D y)
  rw [DiagonalDual.twist_apply,twist,if_neg (by decide),map_neg,map_add,map_add,
    commute (leg c) c.i.property,← null]
  abel

def cycle : (factors p φ).dg.ZMap (ext c).join Z 0 := ⟨arrow c,closed c⟩

#print axioms ext
#print axioms cycle
end FromTest

end Slice
end HigherReconstruction.PointRecovery.Morita
end
