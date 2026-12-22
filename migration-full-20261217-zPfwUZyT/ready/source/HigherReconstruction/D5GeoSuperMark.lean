import HigherReconstruction.D5GeoDGPeriod
import HigherReconstruction.D5GeoSuperPeriod
import HigherReconstruction.D5GeoMFEven
import HigherReconstruction.D5GeoParityEquiv

/-! A chosen ordinary isomorphism on the MF determines the label, and
only the label, on degree zero of the unrolled and transported models. -/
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


def mark : Mark (L K F) R where
  label := (classesE K F (i:=0) rfl).equiv P.classes
  one := by
    rw [← unit]
    exact ((classesE K F (i:=0) rfl).equiv_apply P.classes (F.unity K)).trans P.one
  mul a b := by
    obtain ⟨x,rfl⟩ := cycleE_onto K F (i:=0) rfl a
    obtain ⟨y,rfl⟩ := cycleE_onto K F (i:=0) rfl b
    rw [productEE]
    simp only [← classesE_apply,Classes.equiv_apply,P.mul]

theorem mark_apply (x : F.ZE K) :
    (mark P).label ((classesE K F (i:=0) rfl).q x) = P.classes.q x :=
  Classes.equiv_apply _ _ x

theorem marked (x : F.ZE K) :
    (g.mark (mark P)).label (g.g 0 ((classesE K F (i:=0) rfl).q x)) = P.classes.q x := by
  rw [g.mark_apply,mark_apply]

theorem marked_fold (x : F.ZE K) :
    ((g.period (period K F)).folded (g.mark (mark P))).i (P.classes.q x) =
      (g.period (period K F)).π 0 (g.g 0 ((classesE K F (i:=0) rfl).q x)) := by
  rw [← marked P g x,Period.folded_label]


end Roll

end MF
end Fibre
end HigherReconstruction.D5Contact.Formal.Geometry
