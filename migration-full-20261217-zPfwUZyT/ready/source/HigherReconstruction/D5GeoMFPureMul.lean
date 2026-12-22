import HigherReconstruction.D5GeoMFPure

/-! Closed representatives compute each product in the actual quotient. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Fibre
open Parity
universe u
variable {K S T : Type u} [Field K] [CommRing S] [CommRing T] [Algebra K S] [Algebra K T]
  {m n : ℕ} {f : S}
set_option maxHeartbeats 250000

namespace MF

variable (F : MF S f m n)

theorem q_ee (x : F.ZE K) (y : F.ZE K) :
    F.qE K x * F.qE K y = F.qE K (F.zEE x y) := by
  change F.cls K (F.both x 0) * F.cls K (F.both y 0)=F.cls K (F.both (F.zEE x y) 0)
  refine ((F.cls K).map_mul' _ _).symm.trans ?_
  apply congrArg (F.cls K)
  apply Subtype.ext
  change pack (S:=S) (m:=m) (n:=n) (x.val,0)*pack (S:=S) (m:=m) (n:=n) (y.val,0)=pack (ee x.val y.val,0)
  rw [pack_mul]
  simp [ee,eu,ue,uu]
  rfl

theorem q_eu (x : F.ZE K) (y : F.ZU K) :
    F.qE K x * F.qU K y = F.qU K (F.zEU x y) := by
  change F.cls K (F.both x 0) * F.cls K (F.both 0 y)=F.cls K (F.both 0 (F.zEU x y))
  refine ((F.cls K).map_mul' _ _).symm.trans ?_
  apply congrArg (F.cls K)
  apply Subtype.ext
  change pack (S:=S) (m:=m) (n:=n) (x.val,0)*pack (S:=S) (m:=m) (n:=n) (0,y.val)=pack (0,eu x.val y.val)
  rw [pack_mul]
  simp [ee,eu,ue,uu]
  rfl

theorem q_ue (x : F.ZU K) (y : F.ZE K) :
    F.qU K x * F.qE K y = F.qU K (F.zUE x y) := by
  change F.cls K (F.both 0 x) * F.cls K (F.both y 0)=F.cls K (F.both 0 (F.zUE x y))
  refine ((F.cls K).map_mul' _ _).symm.trans ?_
  apply congrArg (F.cls K)
  apply Subtype.ext
  change pack (S:=S) (m:=m) (n:=n) (0,x.val)*pack (S:=S) (m:=m) (n:=n) (y.val,0)=pack (0,ue x.val y.val)
  rw [pack_mul]
  simp [ee,eu,ue,uu]
  rfl

theorem q_uu (x : F.ZU K) (y : F.ZU K) :
    F.qU K x * F.qU K y = F.qE K (F.zUU x y) := by
  change F.cls K (F.both 0 x) * F.cls K (F.both 0 y)=F.cls K (F.both (F.zUU x y) 0)
  refine ((F.cls K).map_mul' _ _).symm.trans ?_
  apply congrArg (F.cls K)
  apply Subtype.ext
  change pack (S:=S) (m:=m) (n:=n) (0,x.val)*pack (S:=S) (m:=m) (n:=n) (0,y.val)=pack (uu x.val y.val,0)
  rw [pack_mul]
  simp [ee,eu,ue,uu]
  rfl


end MF
end Fibre
end HigherReconstruction.D5Contact.Formal.Geometry
