import HigherReconstruction.D5GeoParityEquiv
import HigherReconstruction.D5GeoOddMove
import HigherReconstruction.D5GeoMFIntrinsic

/-! The mixed actions induced on any actual odd cycle quotient, with formulas. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Fibre
open Parity
universe u

namespace MF
namespace Even
variable {K B S Y : Type u} [Field K] [Ring B] [Algebra K B]
    [CommRing S] [Algebra K S] {m n : ℕ} {f : S} {F : MF S f m n}
    [AddCommGroup Y] [Module K Y] (P : F.Even K B) (C : Classes (F.chain K) Y)

def mixed : FixedPhi.Actions K K B Y :=
  Transport.moved P.fold.actions (P.models.odd.equiv C)

theorem mixed_left (z : F.ZE K) (x : F.ZU K) :
    (P.mixed C).left (P.classes.q z) (C.q x) = C.q (F.zEU z x) := by
  rw [mixed,← P.models.odd.equiv_apply C x,Transport.left,Odd.Fold.action_L,
    ← P.model_even,← P.models.prodEU,Classes.equiv_apply]

theorem mixed_right (x : F.ZU K) (z : F.ZE K) :
    (P.mixed C).right (C.q x) (P.classes.q z) = C.q (F.zUE x z) := by
  rw [mixed,← P.models.odd.equiv_apply C x,Transport.right,Odd.Fold.action_D,
    ← P.model_even,← P.models.prodUE,Classes.equiv_apply]

end Even
end MF
end Fibre
end HigherReconstruction.D5Contact.Formal.Geometry
