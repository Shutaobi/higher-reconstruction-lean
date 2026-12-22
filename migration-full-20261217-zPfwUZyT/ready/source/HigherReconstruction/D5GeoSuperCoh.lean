import HigherReconstruction.D5GeoSuperCycles

/-! The literal parity boundaries and all homogeneous cohomology groups. -/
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

theorem cycleE_zero (h : i%2=0) (x : F.ZE K) :
    cls (L K F) i (cycleE K F h x) = 0 ↔ ∃ y : U S m n, F.d y = x.val := by
  rw [show cls (L K F) i (cycleE K F h x)=0 ↔ _ from At.zero_iff (cycleE K F h x)]
  have g : (i-1)%2=1 := by omega
  constructor
  · rintro ⟨a,ha,e⟩
    obtain ⟨b,rfl⟩ := odd_onto K F g ha
    rw [diff_odd_at K F g (show i-1+1=i by omega),cycleE_val] at e
    exact ⟨b,even_inj K F h e⟩
  · rintro ⟨y,hy⟩
    exact ⟨_,odd_mem K F g y,by
      rw [diff_odd_at K F g (show i-1+1=i by omega),cycleE_val,hy]⟩

def classesE (h : i%2=0) : Classes (F.chain K).flip (H (L K F) i) where
  q := (cls (L K F) i).comp (cycleE K F h)
  onto := (cls_surj (L K F) i).comp (cycleE_onto K F h)
  zero := cycleE_zero K F h

theorem classesE_apply (h : i%2=0) (x : F.ZE K) :
    (classesE K F h).q x = cls (L K F) i (cycleE K F h x) := rfl

theorem cycleU_zero (h : i%2=1) (x : F.ZU K) :
    cls (L K F) i (cycleU K F h x) = 0 ↔ ∃ y : E S m n, F.e y = x.val := by
  rw [show cls (L K F) i (cycleU K F h x)=0 ↔ _ from At.zero_iff (cycleU K F h x)]
  have g : (i-1)%2=0 := by omega
  constructor
  · rintro ⟨a,ha,e⟩
    obtain ⟨b,rfl⟩ := even_onto K F g ha
    rw [diff_even_at K F g (show i-1+1=i by omega),cycleU_val] at e
    exact ⟨b,odd_inj K F h e⟩
  · rintro ⟨y,hy⟩
    exact ⟨_,even_mem K F g y,by
      rw [diff_even_at K F g (show i-1+1=i by omega),cycleU_val,hy]⟩

def classesU (h : i%2=1) : Classes (F.chain K) (H (L K F) i) where
  q := (cls (L K F) i).comp (cycleU K F h)
  onto := (cls_surj (L K F) i).comp (cycleU_onto K F h)
  zero := cycleU_zero K F h

theorem classesU_apply (h : i%2=1) (x : F.ZU K) :
    (classesU K F h).q x = cls (L K F) i (cycleU K F h x) := rfl

end Roll

end MF
end Fibre
end HigherReconstruction.D5Contact.Formal.Geometry
