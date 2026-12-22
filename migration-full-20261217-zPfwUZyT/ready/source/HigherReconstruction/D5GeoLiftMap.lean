import HigherReconstruction.D5GeoPeriodMark
import HigherReconstruction.D5GeoGradedLift

/-! Recover all graded maps and preserve the specified isomorphism
on degree zero. In particular the result at nonpositive degrees is
the one transported through the two given §4 comparisons. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace PeriodFold
open HigherReconstruction.HHPrimitive.COS HigherReconstruction.HHBarMap.DGSide
  HigherReconstruction.Periodic HigherReconstruction.BarCoderivation
universe u
variable {K : Type u} [Field K] {A L L' : AlgebraDG K}

set_option synthInstance.maxHeartbeats 50000
set_option maxHeartbeats 720000
attribute [local instance] Period.totalRing Period.totalAlg Period.totalModule
  Period.foldRing Period.foldAlg Period.foldModule

variable {R S : Type u} [Ring R] [Algebra K R] [Ring S] [Algebra K S]
  {p : Period L} {q : Period L'} {m : Mark L R} {n : Mark L' S}
  {φ : R ≃ₐ[K] S} {A' : AlgebraDG K}

namespace Lift
variable (F : p.Target ≃ₐ[K] q.Target)
  (even : ∀ a, F ((p.folded m).i a) = (q.folded n).i (φ a))
  (odd : ∀ z, F z ∈ (q.folded n).B ↔ z ∈ (p.folded m).B)

def ofMarked (F : p.Target ≃ₐ[K] q.Target)
    (even : ∀ a, F ((p.folded m).i a) = (q.folded n).i (φ a))
    (odd : ∀ z, F z ∈ (q.folded n).B ↔ z ∈ (p.folded m).B) : Lift p q where
  F := F
  odd := odd
  even z := by
    rw [q.ordinary_image n,p.ordinary_image m]
    constructor
    · rintro ⟨a,ha⟩
      obtain ⟨r,rfl⟩ := φ.surjective a
      exact ⟨r,F.injective ((even r).trans ha)⟩
    · rintro ⟨a,rfl⟩
      exact ⟨φ a,(even a).symm⟩

theorem marked (x : H L 0) :
    n.label ((ofMarked F even odd).deg 0 x) = φ (m.label x) := by
  apply (q.folded n).inj
  rw [q.folded_label,commutes,← p.folded_label m]
  exact even _

theorem booth_marked (b : Booth A L) (c : Booth A' L') (x : H A 0) :
    n.label (c.xi.onH 0 (((ofMarked F even odd).graded.restrict b c).g 0 le_rfl x)) =
      φ (m.label (b.xi.onH 0 x)) := by
  change n.label (c.xi.onH 0 (((ofMarked F even odd).graded.lower b c 0 le_rfl) x)) = _
  rw [Graded.lower_eq]
  exact marked F even odd _

end Lift

end PeriodFold
end HigherReconstruction.D5Contact.Formal.Geometry
