import HigherReconstruction.D5GeoLiftMap
import HigherReconstruction.D5GeoGradedConnective

/-! A pair of actual dg comparisons. Both grading conventions and
the two chosen periods are retained; the square on nonpositive
cohomology and the prescribed degree-zero label are part of the output. -/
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

structure Pair (b : Booth A L) (c : Booth A' L') (p : Period L) (q : Period L')
    (m : Mark L R) (n : Mark L' S) (φ : R ≃ₐ[K] S) where
  base : Graded A A'
  whole : Graded L L'
  square : ∀ i : ℤ, i ≤ 0 → ∀ x, c.xi.onH i (base.g i x) = whole.g i (b.xi.onH i x)
  period : whole.g 2 (cls L 2 p.x) = cls L' 2 q.x
  inverse : whole.g (-2) (cls L (-2) p.y) = cls L' (-2) q.y
  mark : ∀ x, n.label (whole.g 0 x) = φ (m.label x)

namespace Pair
variable {b : Booth A L} {c : Booth A' L'}

theorem base_mark (f : Pair b c p q m n φ) (x : H A 0) :
    n.label (c.xi.onH 0 (f.base.g 0 x)) = φ (m.label (b.xi.onH 0 x)) := by
  rw [f.square 0 le_rfl,f.mark]

def ofMarked (b : Booth A L) (c : Booth A' L') (h : A.Connective) (h' : A'.Connective)
    (F : p.Target ≃ₐ[K] q.Target)
    (even : ∀ a, F ((p.folded m).i a) = (q.folded n).i (φ a))
    (odd : ∀ z, F z ∈ (q.folded n).B ↔ z ∈ (p.folded m).B) : Pair b c p q m n φ where
  base := ((Lift.ofMarked F even odd).graded.restrict b c).graded h h'
  whole := (Lift.ofMarked F even odd).graded
  square i hi x := by
    rw [Nonpositive.graded_eq _ _ _ hi]
    exact Graded.lower_eq _ _ _ hi x
  period := (Lift.ofMarked F even odd).period
  inverse := (Lift.ofMarked F even odd).inverse_period
  mark := Lift.marked F even odd

end Pair

end PeriodFold
end HigherReconstruction.D5Contact.Formal.Geometry
