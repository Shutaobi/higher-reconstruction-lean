import HigherReconstruction.OddRoofVertexMC
import HigherReconstruction.OddRoofFlowDR
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 800000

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
variable [CharZero k] {P : Palette k I} {o : Weight.Labels I} {W : ℕ}


open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded

theorem joined_iff_quotient (a b : Right P W) :
    Joined P .even (W:ℤ) a.val b.val ↔
      Quotient.mk (targetEq P W) a = Quotient.mk _ b :=
  ⟨fun h => Quotient.sound h.2.2,fun h => ⟨a.property,b.property,Quotient.exact h⟩⟩

namespace Series
variable (T : Series P W) (dr : DR22 P o W) (g : T.DG o)
    (hk : Cut.TailQuasi P W T.first)

def starRight (x : Left o W k) : Right P W := ⟨T.star x.val,T.takes_direct g x.property⟩

include dr hk in
theorem star_classes :
    ∃ E : Quotient (sourceEq o W k) ≃ Quotient (targetEq P W),
      ∀ x : Left o W k, E (Quotient.mk _ x) = Quotient.mk _ (T.starRight g x) := by
  obtain ⟨E,e⟩ := dr (Weight.actual k o W) (filtered_lie P _ _) T g hk
  exact ⟨E,fun x => e x (T.takes_direct g x.property)⟩

include dr g hk in
theorem joined_iff (x y : Left o W k) :
    Joined P .even (W:ℤ) (T.star x.val) (T.star y.val) ↔ (sourceEq o W k).r x y := by
  obtain ⟨E,e⟩ := T.star_classes dr g hk
  have h := joined_iff_quotient (T.starRight g x) (T.starRight g y)
  rw [← e x,← e y,E.injective.eq_iff] at h
  exact h.trans ⟨Quotient.exact,Quotient.sound⟩

include dr g hk in
theorem reflect_direct {x y : LP k I} (hx : Weight.Point o W x) (hy : Weight.Point o W y)
    (h : Joined P .even (W:ℤ) (T.star x) (T.star y)) : Weight.Connected o W x y :=
  connected ((T.joined_iff dr g hk ⟨x,hx⟩ ⟨y,hy⟩).mp h)

/-- An edge is sent only to a component relation, not to a specified path. -/
def comparison_direct (dr : DR22 P o W) (g : T.DG o)
    (hk : Cut.TailQuasi P W T.first) : Comparison P o W where
  vertex := T.star
  takes := fun _ => T.takes_direct g
  edge := fun x y hx hy e =>
    (T.joined_iff dr g hk ⟨x,hx⟩ ⟨y,hy⟩).mpr (.rel _ _ ⟨e⟩)

theorem equivalence_direct : Function.Bijective (T.comparison_direct dr g hk).pi₀ := by
  obtain ⟨E,e⟩ := T.star_classes dr g hk
  have h : (T.comparison_direct dr g hk).pi₀ = E.toFun := by
    funext z
    refine Quotient.inductionOn z ?_
    intro x
    exact (e x).symm
  rw [h]
  exact E.bijective

#print axioms joined_iff_quotient
#print axioms star_classes
#print axioms joined_iff
#print axioms reflect_direct
#print axioms comparison_direct
#print axioms equivalence_direct
end Series
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
