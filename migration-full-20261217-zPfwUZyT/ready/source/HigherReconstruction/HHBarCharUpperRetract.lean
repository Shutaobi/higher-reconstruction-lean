import HigherReconstruction.HHBarCharUpperSpan
import HigherReconstruction.HHBarCharDGCornerIso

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
structure Retract (U V : Probe A p) where
  inn : Ar U V 0
  out : Ar V U 0
  di : (H U V).d 0 inn=0
  do' : (H V U).d 0 out=0
  back : op (zero_add 0) out inn = idP U

namespace Retract
variable (S : Retract U V)
def proj := op (zero_add 0) S.inn S.out

theorem back_value (x : U.space) : S.out.val (S.inn.val x) = x :=
  DFunLike.congr_fun (congrArg Subtype.val S.back) x

def spread := (pre V S.do').comp (post U S.di)
def trim := (pre U S.di).comp (post V S.do')

theorem spread_value (x : Ar U U n) (v : V.space) :
    (S.spread.app n x).val v = S.inn.val (x.val (S.out.val v)) := rfl
theorem trim_value (x : Ar V V n) (v : U.space) :
    (S.trim.app n x).val v = S.out.val (x.val (S.inn.val v)) := rfl
theorem proj_value (v : V.space) :
    S.proj.val v = S.inn.val (S.out.val v) := rfl

theorem trim_spread (x : Ar U U n) : S.trim.app n (S.spread.app n x) = x := by
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  rw [trim_value,spread_value,back_value,back_value]

theorem spread_trim (x : Ar V V n) :
    S.spread.app n (S.trim.app n x) = op (zero_add n) S.proj (op (add_zero n) x S.proj) := rfl

theorem stable_left (x : Ar U U n) : op (zero_add n) S.proj (S.spread.app n x) = S.spread.app n x := by
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  rw [op_app,proj_value,spread_value,back_value]

theorem stable_right (x : Ar U U n) : op (add_zero n) (S.spread.app n x) S.proj = S.spread.app n x := by
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  rw [op_app,proj_value,spread_value,back_value,spread_value]

theorem spread_mul (e : i+j=n) (x : Ar U U i) (y : Ar U U j) :
    S.spread.app n (op e x y) = op e (S.spread.app i x) (S.spread.app j y) := by
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  rw [spread_value,op_app,op_app,spread_value,spread_value,back_value]

variable {k : Type v} [Field k] (φ : k →+* A)
def over (n : ℤ) : (Endk φ U).c.X n →ₗ[k] (Endk φ V).c.X n where
  toFun := S.spread.app n
  map_add' := (S.spread.app n).map_add
  map_smul' a x := (S.spread.app n).map_smul (φ a) x

theorem faithful (n : ℤ) : Function.Injective (S.over φ n) := by
  intro x y e
  exact (S.trim_spread x).symm.trans ((congrArg (S.trim.app n) e).trans (S.trim_spread y))

#print axioms trim_spread
#print axioms spread_trim
#print axioms spread_mul
end Retract


end Characteristic.Upper
end HigherReconstruction
