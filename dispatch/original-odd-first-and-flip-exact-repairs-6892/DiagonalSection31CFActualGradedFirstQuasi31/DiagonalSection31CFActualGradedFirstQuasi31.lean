import HigherReconstruction.DiagonalNormalTaylorCriterion
import HigherReconstruction.OddRoofTailQuasi

/-! A source first map with zero source differential on each positive
piece is a quasi-isomorphism into the actual fixed odd tail if its
literal projection is the existing even first quasi-isomorphism.
The lift uses the native fixed-to-even contraction in the SAME tail. -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
open HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]

namespace Taylor
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
namespace Prism
open Characteristic
open Twist (Fn boundary)
open scoped TensorProduct
namespace LaurentRoof
namespace PolyComparison.Flow
open Finset
open DiscChart
variable {P : Palette k I} {W : ℕ}
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open Weight (Key wt)
namespace Grid
open scoped Classical

variable [CharZero k]
open scoped Classical

structure FixedFirstQuasi31 (P : Palette k I) (W : ℕ) (U : ℤ → HigherReconstruction.ContactFormal.Series.Poly k I → Arrays P) : Prop where
  closed : ∀ {r p x}, 1 ≤ r → x ∈ Weight.space k I W p r →
    U p x ∈ tail P .fixed W r p ∧ dAt P .fixed p (U p x) = 0
  lift : ∀ {r p y}, 1 ≤ r → y ∈ tail P .fixed W r p → dAt P .fixed p y=0 →
    ∃ x ∈ Weight.space k I W p r, ∃ b ∈ tail P .fixed W r (p-1),
      U p x + dAt P .fixed (p-1) b = y
  detect : ∀ {r p x b}, 1 ≤ r → x ∈ Weight.space k I W p r →
    b ∈ tail P .fixed W r (p-1) → U p x = dAt P .fixed (p-1) b → x=0

theorem fixedFirstQuasiOfLiteral31 {U V : ℤ → HigherReconstruction.ContactFormal.Series.Poly k I → Arrays P}
    (hclosed : ∀ {r p x}, 1 ≤ r → x ∈ Weight.space k I W p r →
      U p x ∈ tail P .fixed W r p ∧ dAt P .fixed p (U p x) = 0)
    (hread : ∀ p x, restrict P (U p x) = V p x) (hV : Cut.TailQuasi P W V) :
    FixedFirstQuasi31 P W U := by
  refine ⟨fun hr hx => hclosed hr hx,?_,?_⟩
  · intro r p y hr hy hc
    have Q := literal_every_tail P (W:ℤ) r
    have Cy : dAt P .even p (restrict P y) = 0 := by
      rw [Q.chain p y,hc,map_zero]
    obtain ⟨x,hx,b,hb,he⟩ := hV.lift hr (Q.preserves hy) Cy
    obtain ⟨hu,cu⟩ := hclosed hr hx
    have hb' : dAt P .even (p-1) b = restrict P (y-U p x) := by
      rw [map_sub,hread p x]
      rw [← he]
      abel
    have hz' : dAt P .fixed p (y-U p x) = 0 := by
      rw [map_sub,hc,cu,sub_zero]
    obtain ⟨c,ht,et⟩ := Q.inj ((tail P .fixed _ _ _).sub_mem hy hu) hz' hb hb'
    refine ⟨x,hx,c,ht,?_⟩
    rw [et]
    abel
  · intro r p x b hr hx hb he
    have Q := literal_every_tail P (W:ℤ) r
    apply hV.detect hr hx (Q.preserves hb)
    rw [Q.chain (p-1) b,← hread p x,he]

#print axioms fixedFirstQuasiOfLiteral31
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
