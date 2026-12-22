import HigherReconstruction.D5GeoMFNull

/-! Even and odd classes span the quotient with zero intersection. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Fibre
open Parity
universe u
variable {K S T : Type u} [Field K] [CommRing S] [CommRing T] [Algebra K S] [Algebra K T]
  {m n : ℕ} {f : S}
set_option maxHeartbeats 240000

namespace MF

variable (F : MF S f m n)

def together (K : Type u) [Field K] [Algebra K S] : F.ZE K × F.ZU K →ₗ[K] F.Coh K where
  toFun z := F.cls K (F.both z.1 z.2)
  map_add' x y := by
    change F.cls K (F.both (x.1+y.1) (x.2+y.2))=_
    rw [both_add];exact (F.cls K).map_add' _ _
  map_smul' c x := by
    have e : F.both (c • x.1) (c • x.2) = c • F.both x.1 x.2 :=
      Subtype.ext (pack.map_smul_of_tower c (x.1.val,x.2.val))
    change F.cls K (F.both (c • x.1) (c • x.2))=_
    rw [e];exact (F.cls K).toLinearMap.map_smul' _ _

def qE (K : Type u) [Field K] [Algebra K S] : F.ZE K →ₗ[K] F.Coh K :=
  (F.together K).comp (LinearMap.inl K _ _)

def qU (K : Type u) [Field K] [Algebra K S] : F.ZU K →ₗ[K] F.Coh K :=
  (F.together K).comp (LinearMap.inr K _ _)

theorem q_add (a : F.ZE K) (b : F.ZU K) :
    F.qE K a+F.qU K b=F.cls K (F.both a b) := by
  change F.cls K (F.both a 0)+F.cls K (F.both 0 b)=_
  have e := F.both_add a 0 0 b
  rw [add_zero,zero_add] at e
  rw [e]
  exact ((F.cls K).map_add' _ _).symm

theorem q_one : F.qE K (F.unity K)=1 := by
  change F.cls K (F.both (F.unity K) 0)=1
  rw [both_one];exact (F.cls K).map_one'

theorem cls_surj (w : F.Coh K) : ∃ r : F.cycles K, F.cls K r=w := by
  induction w using Quotient.inductionOn' with
  | _ r => exact ⟨r,rfl⟩

theorem q_split (w : F.Coh K) : ∃ a : F.ZE K, ∃ b : F.ZU K, F.qE K a+F.qU K b=w := by
  obtain ⟨r,hr⟩ := F.cls_surj w
  obtain ⟨a,b,rfl⟩ := F.both_onto r
  exact ⟨a,b,(F.q_add a b).trans hr⟩

theorem qE_zero (a : F.ZE K) : F.qE K a=0 ↔ ∃ x, F.d x=a.val := by
  change F.cls K (F.both a 0)=0 ↔ _
  rw [cls_zero]
  exact and_iff_left ⟨0,map_zero _⟩

theorem qU_zero (b : F.ZU K) : F.qU K b=0 ↔ ∃ y, F.e y=b.val := by
  change F.cls K (F.both 0 b)=0 ↔ _
  rw [cls_zero]
  exact and_iff_right ⟨0,map_zero _⟩

theorem q_disjoint (a : F.ZE K) (b : F.ZU K) (h : F.qE K a=F.qU K b) :
    F.qE K a=0 := by
  have e : F.cls K (F.both a (-b))=0 := by
    rw [← q_add,map_neg,h,add_neg_cancel]
  exact (F.qE_zero a).mpr (((F.cls_zero a (-b)).mp e).1)

end MF
end Fibre
end HigherReconstruction.D5Contact.Formal.Geometry
