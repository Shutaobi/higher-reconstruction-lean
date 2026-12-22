import HigherReconstruction.OddRoofFlowSimplex
import HigherReconstruction.DiagonalNormalTaylorCriterion
/-! Exact named external input: the component-level consequence of
Dolgushev–Rogers arXiv:1407.6735 Theorem 2.2 for these two filtered
complexes. Its representative formula uses (2.11) on the very same
Taylor map. The quasi-isomorphism hypothesis concerns *each* tail.
No reflection premise on an arbitrary comparison is accepted. -/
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

def DR22 (P : Palette k I) (o : Weight.Labels I) (W : ℕ) : Prop :=
  Weight.Filtered k o W → FilteredLie P .even (W:ℤ) →
  ∀ (T : Series P W), T.DG o → Cut.TailQuasi P W T.first →
    ∃ E : Quotient (sourceEq o W k) ≃ Quotient (targetEq P W),
      ∀ (x : Left o W k) (h : MC P .even (W:ℤ) (T.star x.val)),
        E (Quotient.mk _ x) = Quotient.mk _ ⟨T.star x.val,h⟩

namespace Series
variable (T : Series P W) {a b : ℕ → LP k I} {x y : LP k I}
    {r s p : ℤ} {u v : Word k I}


theorem component_equivalence (ext : DR214 P o W) (dr : DR22 P o W)
    (g : T.DG o) (hk : Cut.TailQuasi P W T.first) :
    Function.Bijective (T.comparison ext g).pi₀ := by
  obtain ⟨E,e⟩ := dr (Weight.actual k o W) (filtered_lie P _ _) T g hk
  have h : (T.comparison ext g).pi₀ = E.toFun := by
    funext v
    refine Quotient.inductionOn v ?_
    intro a
    exact (e a (T.takes ext g a.property)).symm
  rw [h]
  exact E.bijective

theorem reflect (ext : DR214 P o W) (dr : DR22 P o W) (g : T.DG o)
    (hk : Cut.TailQuasi P W T.first)
    (hx : Weight.Point o W x) (hy : Weight.Point o W y)
    (h : Joined P .even (W:ℤ) (T.star x) (T.star y)) : Weight.Connected o W x y :=
  (T.comparison ext g).reflects (T.component_equivalence ext dr g hk).1 hx hy rfl rfl h

#print axioms DR22
#print axioms component_equivalence
#print axioms reflect
end Series
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
