import HigherReconstruction.D5GeoSuperOps
import HigherReconstruction.D5GeoGradedMultiply

/-! Closed parity representatives give all homogeneous cycles. -/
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

theorem diff_even_at (h : i%2=0) (eq : i+1=j) (x : E S m n) :
    (L K F).d (even K F h x) = odd K F (i:=j) (by omega) (F.e x) := by
  subst j
  exact diff_even K F h x

def cycleE (h : i%2=0) : F.ZE K →ₗ[K] Cy (L K F) i where
  toFun x := ⟨even K F h x.val,even_mem K F h _,by
    change (L K F).d (even K F h x.val)=0
    rw [diff_even,F.e_z,map_zero]⟩
  map_add' x y := Subtype.ext (map_add (even K F h) x.val y.val)
  map_smul' c x := Subtype.ext (map_smul (even K F h) c x.val)

theorem cycleE_val (h : i%2=0) (x : F.ZE K) :
    (cycleE K F h x).val = even K F h x.val := rfl

theorem cycleE_onto (h : i%2=0) : Function.Surjective (cycleE K F h) := by
  intro x
  obtain ⟨a,ha⟩ := even_onto K F h x.property.1
  have hc : (L K F).d (even K F h a)=0 := ha.symm ▸ (show (L K F).d x.val=0 from x.property.2)
  rw [diff_even] at hc
  have hz : F.e a=0 :=
    (odd_inj K F (i:=i+1) (by omega)) (hc.trans (map_zero _).symm)
  exact ⟨⟨a,hz⟩,Subtype.ext ha⟩

theorem diff_odd_at (h : i%2=1) (eq : i+1=j) (x : U S m n) :
    (L K F).d (odd K F h x) = even K F (i:=j) (by omega) (F.d x) := by
  subst j
  exact diff_odd K F h x

def cycleU (h : i%2=1) : F.ZU K →ₗ[K] Cy (L K F) i where
  toFun x := ⟨odd K F h x.val,odd_mem K F h _,by
    change (L K F).d (odd K F h x.val)=0
    rw [diff_odd,F.d_z,map_zero]⟩
  map_add' x y := Subtype.ext (map_add (odd K F h) x.val y.val)
  map_smul' c x := Subtype.ext (map_smul (odd K F h) c x.val)

theorem cycleU_val (h : i%2=1) (x : F.ZU K) :
    (cycleU K F h x).val = odd K F h x.val := rfl

theorem cycleU_onto (h : i%2=1) : Function.Surjective (cycleU K F h) := by
  intro x
  obtain ⟨a,ha⟩ := odd_onto K F h x.property.1
  have hc : (L K F).d (odd K F h a)=0 := ha.symm ▸ (show (L K F).d x.val=0 from x.property.2)
  rw [diff_odd] at hc
  have hz : F.d a=0 :=
    (even_inj K F (i:=i+1) (by omega)) (hc.trans (map_zero _).symm)
  exact ⟨⟨a,hz⟩,Subtype.ext ha⟩

end Roll

end MF
end Fibre
end HigherReconstruction.D5Contact.Formal.Geometry
