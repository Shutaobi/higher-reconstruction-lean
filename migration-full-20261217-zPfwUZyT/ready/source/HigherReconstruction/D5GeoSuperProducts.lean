import HigherReconstruction.D5GeoSuperCoh

/-! The products on cohomology really are the four compositions. -/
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
variable (K)
open HigherReconstruction.HHPrimitive.COS HigherReconstruction.Periodic
  HigherReconstruction.HHBarMap.DGSide PeriodFold
variable (F : MF S f m n) {i j k : ℤ}

theorem unit : cycleE K F (i:=0) rfl (F.unity K) = unitCy (L K F) :=
  Subtype.ext (even_one K F)

theorem productEE (h : i%2=0) (g : j%2=0) (e : i+j=k) (x : F.ZE K) (y : F.ZE K) :
    HigherReconstruction.Periodic.product (cycleE K F h x) (cycleE K F g y) e =
      cycleE K F (i:=k) (by omega) (F.zEE x y) :=
  Subtype.ext (mul_ee K F h g e x.val y.val)

theorem multiplyEE (h : i%2=0) (g : j%2=0) (e : i+j=k) (x : F.ZE K) (y : F.ZE K) :
    multiply ((classesE K F h).q x) ((classesE K F g).q y) e =
      (classesE K F (i:=k) (by omega)).q (F.zEE x y) := by
  simp only [classesE_apply,multiply_cls,productEE]

theorem productEU (h : i%2=0) (g : j%2=1) (e : i+j=k) (x : F.ZE K) (y : F.ZU K) :
    HigherReconstruction.Periodic.product (cycleE K F h x) (cycleU K F g y) e =
      cycleU K F (i:=k) (by omega) (F.zEU x y) :=
  Subtype.ext (mul_eu K F h g e x.val y.val)

theorem multiplyEU (h : i%2=0) (g : j%2=1) (e : i+j=k) (x : F.ZE K) (y : F.ZU K) :
    multiply ((classesE K F h).q x) ((classesU K F g).q y) e =
      (classesU K F (i:=k) (by omega)).q (F.zEU x y) := by
  simp only [classesE_apply,classesU_apply,multiply_cls,productEU]

theorem productUE (h : i%2=1) (g : j%2=0) (e : i+j=k) (x : F.ZU K) (y : F.ZE K) :
    HigherReconstruction.Periodic.product (cycleU K F h x) (cycleE K F g y) e =
      cycleU K F (i:=k) (by omega) (F.zUE x y) :=
  Subtype.ext (mul_ue K F h g e x.val y.val)

theorem multiplyUE (h : i%2=1) (g : j%2=0) (e : i+j=k) (x : F.ZU K) (y : F.ZE K) :
    multiply ((classesU K F h).q x) ((classesE K F g).q y) e =
      (classesU K F (i:=k) (by omega)).q (F.zUE x y) := by
  simp only [classesE_apply,classesU_apply,multiply_cls,productUE]

theorem productUU (h : i%2=1) (g : j%2=1) (e : i+j=k) (x : F.ZU K) (y : F.ZU K) :
    HigherReconstruction.Periodic.product (cycleU K F h x) (cycleU K F g y) e =
      cycleE K F (i:=k) (by omega) (F.zUU x y) :=
  Subtype.ext (mul_uu K F h g e x.val y.val)

theorem multiplyUU (h : i%2=1) (g : j%2=1) (e : i+j=k) (x : F.ZU K) (y : F.ZU K) :
    multiply ((classesU K F h).q x) ((classesU K F g).q y) e =
      (classesE K F (i:=k) (by omega)).q (F.zUU x y) := by
  simp only [classesE_apply,classesU_apply,multiply_cls,productUU]

end Roll

end MF
end Fibre
end HigherReconstruction.D5Contact.Formal.Geometry
