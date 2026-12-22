import HigherReconstruction.OddRoofPolyConstant
import HigherReconstruction.OddRoofPolyComponents
/-! The path relation used by the scalar proof and the quotient on
actual MC vertices agree in both directions. An interval comparison
needs only actual edge preservation; taking constant loops gives
preservation of MC points automatically. -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 800000

namespace Taylor
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
namespace Prism
open Characteristic
open Twist (Fn boundary)
open scoped TensorProduct
namespace LaurentRoof
variable {J : Type*} [Fintype J] [DecidableEq J] [CharZero k]
variable (L : Unary.Strict (evenWeights k I) (evenWeights k J))


namespace PolyComparison
open DiscChart.Weight
variable {P : Palette k I} {o : Labels I} {W : ℕ}

omit [CharZero k] in
theorem to_quotient {x y : LP k I} (h : Connected o W x y)
    (hx : Point o W x) (hy : Point o W y) :
    (sourceEq o W k).r ⟨x,hx⟩ ⟨y,hy⟩ := by
  change Relation.EqvGen (fun a b : Left o W k => Nonempty (Step o W a.val b.val))
    ⟨x,hx⟩ ⟨y,hy⟩
  induction h with
  | rel _ _ h => exact .rel _ _ h
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ (ih hy hx)
  | trans x y t p _ ih jh =>
    have mid : Point o W y := (Connected.points p).mp hx
    exact .trans _ _ _ (ih hx mid) (jh mid hy)

omit [CharZero k] in
theorem source_classes (x y : Left o W k) :
    Quotient.mk (sourceEq o W k) x = Quotient.mk _ y ↔ Connected o W x.val y.val :=
  ⟨fun e => connected (Quotient.exact e),fun h =>
    Quotient.sound (to_quotient h x.property y.property)⟩

theorem target_classes (x y : Right P W) :
    Quotient.mk (targetEq P W) x = Quotient.mk _ y ↔
      Joined P .even (W:ℤ) x.val y.val :=
  ⟨fun e => ⟨x.property,y.property,Quotient.exact e⟩,fun h => Quotient.sound h.2.2⟩

def on_edges (f : LP k I → Arrays P)
    (hf : ∀ x y, Step o W x y → Joined P .even (W:ℤ) (f x) (f y)) : Comparison P o W where
  vertex := f
  takes := fun _ h => (hf _ _ (loop h)).1
  edge := fun x y _ _ => hf x y

theorem Comparison.injective_iff (Q : Comparison P o W) :
    Function.Injective Q.pi₀ ↔ ∀ x y : LP k I, Point o W x → Point o W y →
      Joined P .even (W:ℤ) (Q.vertex x) (Q.vertex y) → Connected o W x y := by
  constructor
  · intro i x y hx hy h
    exact Q.reflects i hx hy rfl rfl h
  · intro f a b
    refine Quotient.inductionOn₂ a b ?_
    intro x y h
    apply (source_classes x y).mpr
    exact f _ _ x.property y.property ((target_classes (Q.toRight x) (Q.toRight y)).mp h)

#print axioms to_quotient
#print axioms source_classes
#print axioms target_classes
#print axioms on_edges
#print axioms Comparison.injective_iff
end PolyComparison
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
