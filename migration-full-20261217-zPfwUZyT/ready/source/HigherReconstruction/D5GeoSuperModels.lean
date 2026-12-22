import HigherReconstruction.D5GeoSuperFold
import HigherReconstruction.D5GeoMFModels

/-!
Independent of a geometric comparison. If an integer-graded dg model
has been identified, its specified unrolling yields all four folded
compositions directly from the matrices.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Fibre
open Parity
universe u
variable {K S T : Type u} [Field K] [CommRing S] [CommRing T] [Algebra K S] [Algebra K T]
  {m n : ℕ} {f : S}
set_option maxHeartbeats 800000

namespace MF

namespace Roll
open Unroll
open HigherReconstruction.HHPrimitive.COS HigherReconstruction.Periodic
  HigherReconstruction.HHBarMap.DGSide PeriodFold
set_option synthInstance.maxHeartbeats 50000
set_option maxHeartbeats 980000
attribute [local instance] Period.totalRing Period.totalAlg Period.totalModule
  Period.foldRing Period.foldAlg Period.foldModule
variable {F : MF S f m n} {R : Type u} [Ring R] [Algebra K R] {A : AlgebraDG K}
    (P : F.Even K R) (g : Graded (L K F) A)


def models : Models F ((g.period (period K F)).folded (g.mark (mark P))) where
  even := P.classes
  odd := oddClasses P g
  one := P.one
  prodEE := P.mul
  prodEU x y := by
    apply Subtype.ext
    change ((oddClasses P g).q _).val =
      ((g.period (period K F)).folded (g.mark (mark P))).i (P.classes.q x) *
      ((oddClasses P g).q y).val
    rw [oddClasses_apply,evenClasses_apply,oddClasses_apply,
      ← toFold_mul g _ _ (show (0:ℤ)+1=1 by rfl),multiplyEU]
  prodUE x y := by
    apply Subtype.ext
    change ((oddClasses P g).q _).val =
      ((oddClasses P g).q x).val *
      ((g.period (period K F)).folded (g.mark (mark P))).i (P.classes.q y)
    rw [oddClasses_apply,oddClasses_apply,evenClasses_apply,
      ← toFold_mul g _ _ (show (1:ℤ)+0=1 by rfl),multiplyUE]
  prodUU x y := by
    rw [evenClasses_apply,oddClasses_apply,oddClasses_apply,
      ← toFold_mul g _ _ (show (1:ℤ)+1=2 by rfl),multiplyUU,toFold_two]

theorem models_even (x : F.ZE K) : (models P g).even.q x=P.classes.q x := rfl
theorem models_odd (x : F.ZU K) :
    ((models P g).odd.q x).val =
      (g.period (period K F)).π 1 (g.g 1 ((classesU K F (i:=1) rfl).q x)) := rfl


end Roll

end MF
end Fibre
end HigherReconstruction.D5Contact.Formal.Geometry
