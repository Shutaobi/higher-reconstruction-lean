import HigherReconstruction.D5GeoSuperMark

/-!
The degree-two product is carried back to the ordinary sheet by
the chosen period. This is where an unmarked ordinary identification
alone would not suffice.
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


def toFold (i : ℤ) : H (L K F) i →ₗ[K] (g.period (period K F)).Target :=
  ((g.period (period K F)).π i).comp (g.g i).toLinearMap

theorem toFold_apply (i : ℤ) (x : H (L K F) i) :
    toFold g i x = (g.period (period K F)).π i (g.g i x) := rfl

theorem toFold_mul {i j k : ℤ} (x : H (L K F) i) (y : H (L K F) j) (e : i+j=k) :
    toFold g k (multiply x y e)=toFold g i x * toFold g j y := by
  rw [toFold_apply,toFold_apply,toFold_apply,g.mul]
  obtain ⟨a,ha⟩ := cls_surj A i (g.g i x)
  obtain ⟨b,hb⟩ := cls_surj A j (g.g j y)
  rw [← ha,← hb,multiply_cls,Period.π_product]

theorem toFold_period :
    toFold g 2 ((classesE K F (i:=2) rfl).q (F.unity K))=1 := by
  rw [toFold_apply,← period_x,← g.period_x]
  exact (g.period (period K F)).fold_period

theorem unity_mul (x : F.ZE K) : F.zEE (F.unity K) x=x := by
  apply Subtype.ext
  rfl

theorem toFold_two (x : F.ZE K) :
    toFold g 2 ((classesE K F (i:=2) rfl).q x) =
    toFold g 0 ((classesE K F (i:=0) rfl).q x) := by
  have h := toFold_mul g ((classesE K F (i:=2) rfl).q (F.unity K))
    ((classesE K F (i:=0) rfl).q x) (show (2:ℤ)+0=2 by rfl)
  rw [toFold_period,one_mul,multiplyEE,unity_mul] at h
  exact h

def oddClasses : Classes (F.chain K) ((g.period (period K F)).folded (g.mark (mark P))).B :=
  (classesU K F (i:=1) rfl).through ((g.g 1).trans ((g.period (period K F)).project 1))

theorem oddClasses_apply (x : F.ZU K) :
    ((oddClasses P g).q x).val = toFold g 1 ((classesU K F (i:=1) rfl).q x) := rfl

theorem evenClasses_apply (x : F.ZE K) :
    ((g.period (period K F)).folded (g.mark (mark P))).i (P.classes.q x) =
      toFold g 0 ((classesE K F (i:=0) rfl).q x) := marked_fold P g x


end Roll

end MF
end Fibre
end HigherReconstruction.D5Contact.Formal.Geometry
