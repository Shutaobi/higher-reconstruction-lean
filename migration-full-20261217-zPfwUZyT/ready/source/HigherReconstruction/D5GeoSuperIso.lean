import HigherReconstruction.D5GeoMFIntrinsic
import HigherReconstruction.D5GeoMFIdentify
import HigherReconstruction.D5GeoSuperModels

/-!
The cycle/null algebra of the two-periodic pair is canonically the
ordinary quotient of graded cohomology by u−1. The morphism sends
each closed representative to its own sheet, with prescribed mark.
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


def iso : F.Coh K ≃ₐ[K] (g.period (period K F)).Target :=
  P.models.iso (models P g) (fun _ => rfl)

theorem iso_even (a : R) : iso P g (P.fold.i a)=
    ((g.period (period K F)).folded (g.mark (mark P))).i a :=
  P.models.iso_even (models P g) (fun _ => rfl) a

theorem iso_qE (x : F.ZE K) : iso P g (F.qE K x)=toFold g 0 ((classesE K F (i:=0) rfl).q x) := by
  rw [← P.incl_apply]
  exact (iso_even P g (P.classes.q x)).trans (evenClasses_apply P g x)

theorem iso_qU (x : F.ZU K) : iso P g (F.qU K x)=toFold g 1 ((classesU K F (i:=1) rfl).q x) :=
  P.models.iso_cycle (models P g) (fun _ => rfl) x

theorem iso_odd_iff (x : F.Coh K) : iso P g x ∈ (g.period (period K F)).G 1 ↔
    x ∈ LinearMap.range (F.qU K) :=
  P.models.iso_odd_iff (models P g) (fun _ => rfl) x


end Roll

end MF
end Fibre
end HigherReconstruction.D5Contact.Formal.Geometry
