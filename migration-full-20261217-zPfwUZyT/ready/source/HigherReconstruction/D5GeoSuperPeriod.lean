import HigherReconstruction.D5GeoSuperProducts
import HigherReconstruction.D5GeoTotalPeriod

/-!
The marked hypersurface period is the identity endomorphism on the
sheet of degree two. It commutes strictly, already before quotienting.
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
variable (K)
open HigherReconstruction.HHPrimitive.COS HigherReconstruction.Periodic
  HigherReconstruction.HHBarMap.DGSide PeriodFold
variable (F : MF S f m n) {i j k : ℤ}


def shift (h : i%2=0) : Cy (L K F) i := cycleE K F h (F.unity K)

theorem shift_val (h : i%2=0) :
    (shift K F h).val = even K F h (LinearMap.id,LinearMap.id) := rfl

theorem shift_inverse (h : i%2=0) (g : j%2=0) (e : i+j=0) :
    (shift K F h).val*(shift K F g).val = 1 := by
  rw [shift_val,shift_val,mul_ee K F h g e]
  exact even_one K F

theorem shift_comm (h : i%2=0) {x : (L K F).T} (hx : x ∈ (L K F).W j) :
    (shift K F h).val*x=x*(shift K F h).val := by
  rw [shift_val]
  rcases Int.emod_two_eq_zero_or_one j with g|g
  · obtain ⟨y,rfl⟩ := even_onto K F g hx
    rw [mul_ee K F h g rfl,mul_ee K F g h (add_comm j i)]
    rfl
  · obtain ⟨y,rfl⟩ := odd_onto K F g hx
    rw [mul_eu K F h g rfl,mul_ue K F g h (add_comm j i)]
    rfl

def period : Period (L K F) where
  x := shift K F rfl
  y := shift K F rfl
  xy := ⟨0,Submodule.zero_mem _,by
    rw [shift_inverse (i:=2) (j:=-2) K F rfl rfl rfl,sub_self,map_zero]⟩
  yx := ⟨0,Submodule.zero_mem _,by
    rw [shift_inverse (i:=-2) (j:=2) K F rfl rfl rfl,sub_self,map_zero]⟩
  central i a := ⟨0,Submodule.zero_mem _,by
    rw [shift_comm K F (i:=2) rfl a.property.1,sub_self,map_zero]⟩

theorem period_x : cls (L K F) 2 (period K F).x = (classesE K F (i:=2) rfl).q (F.unity K) := rfl
theorem period_y : cls (L K F) (-2) (period K F).y =
    (classesE K F (i:=-2) rfl).q (F.unity K) := rfl


end Roll

end MF
end Fibre
end HigherReconstruction.D5Contact.Formal.Geometry
