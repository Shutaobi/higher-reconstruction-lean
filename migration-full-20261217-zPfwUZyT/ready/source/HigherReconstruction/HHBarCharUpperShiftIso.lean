import HigherReconstruction.HHBarCharUpperScalars
import HigherReconstruction.HHBarCharUpperShift

noncomputable section
namespace HigherReconstruction
open DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalRect DiagonalEnriched
universe u v
variable {A : Type u} [CommRing A] {p : Periodic A}
  {U V W Z : Probe A p} {i j n q t l : ℤ}
set_option maxHeartbeats 480000

namespace Characteristic.Upper

open StrictMaps
variable (V : Probe A p) (r : ℤ)

def suspend : Strict (endDG V) (endDG (V.shift r)) where
  f := shiftIn V r
  one := by
    change raise V r 0 (sign (A:=A) (r*0) _ (idP V)) = idP (V.shift r)
    rw [mul_zero,sign_eval]
    rfl
  mul := shift_mul r

theorem shift_injective (n : ℤ) : Function.Injective ((shiftIn V r).app n) :=
  Function.LeftInverse.injective (out_in r n)

def desuspend : Strict (endDG (V.shift r)) (endDG V) where
  f := {
    app := shiftOut V r
    comm := by
      intro i x
      apply shift_injective V r (i+1)
      change (shiftIn V r).app (i+1) ((H V V).d i (shiftOut V r i x)) =
        (shiftIn V r).app (i+1) (shiftOut V r (i+1) _)
      rw [← (shiftIn V r).comm,in_out,in_out]
      rfl }
  one := by
    change lower V r 0 (sign (A:=A) (r*0) _ (idP (V.shift r))) = idP V
    rw [mul_zero,sign_eval]
    rfl
  mul := by
    intro i j n e x y
    apply shift_injective V r n
    change (shiftIn V r).app n (shiftOut V r n (op e x y)) =
      (shiftIn V r).app n (op e (shiftOut V r i x) (shiftOut V r j y))
    rw [in_out,shift_mul,in_out,in_out]

theorem suspend_back (n : ℤ) (x : (endDG V).c.X n) :
    (desuspend V r).f.app n ((suspend V r).f.app n x) = x := out_in r n _

theorem back_suspend (n : ℤ) (x : (endDG (V.shift r)).c.X n) :
    (suspend V r).f.app n ((desuspend V r).f.app n x) = x := in_out r n _

theorem back_injective (n : ℤ) : Function.Injective ((desuspend V r).f.app n) :=
  Function.LeftInverse.injective (back_suspend V r n)

theorem back_cover : Cover (desuspend V r).f where
  onto n x := ⟨_,suspend_back V r n x⟩
  acyclic n x _ hx := by
    have e := back_injective V r (n+1) (hx.trans (map_zero _).symm)
    exact ⟨0,by rw [map_zero,e],map_zero _⟩

#print axioms suspend
#print axioms desuspend
#print axioms back_cover


end Characteristic.Upper
end HigherReconstruction
