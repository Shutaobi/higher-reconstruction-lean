import HigherReconstruction.OddRoofPolySource
import HigherReconstruction.OddRoofSmithEndpoint
/-! Actual quotients by finite strings of interval edges. The
odd-to-even reduction is already proved separately. The even
formality input to this module is OPEN: build Comparison for the
filtered Taylor expansion, identify its values on the two scalars,
and prove injectivity of its induced map by filtered DR. -/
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
variable (P : Palette k I) (o : Labels I) (W : ℕ)

abbrev LP (k I : Type*) [Field k] := ContactFormal.Series.Poly k I
abbrev Left (k : Type*) [Field k] := { x : LP k I // Point o W x }
abbrev Right := { a : Arrays P // MC P .even (W:ℤ) a }

def sourceEq (k : Type*) [Field k] : Setoid (Left o W k) where
  r := Relation.EqvGen (fun a b => Nonempty (Step o W a.val b.val))
  iseqv := ⟨fun _ => .refl _,fun e => .symm _ _ e,fun h e => .trans _ _ _ h e⟩

def targetEq : Setoid (Right P W) where
  r a b := Relation.EqvGen (Edge P .even (W:ℤ)) a.val b.val
  iseqv := ⟨fun _ => .refl _,fun e => .symm _ _ e,fun h e => .trans _ _ _ h e⟩

structure Comparison where
  vertex : LP k I → Arrays P
  takes : ∀ p, Point o W p → MC P .even (W:ℤ) (vertex p)
  edge : ∀ a b, Point o W a → Point o W b → Step o W a b →
    Joined P .even (W:ℤ) (vertex a) (vertex b)

variable {P o W}

def Comparison.toRight (Q : Comparison P o W) (p : Left o W k) : Right P W :=
  ⟨Q.vertex p.val,Q.takes _ p.property⟩

theorem Comparison.respects (Q : Comparison P o W) (a b : Left o W k)
    (h : (sourceEq o W k).r a b) :
    (targetEq P W).r (Q.toRight a) (Q.toRight b) := by
  change Relation.EqvGen (fun a b : Left o W k => Nonempty (Step o W a.val b.val)) a b at h
  change Relation.EqvGen (Edge P .even (W:ℤ)) (Q.vertex a.val) (Q.vertex b.val)
  induction h with
  | rel x y r => exact (Q.edge _ _ x.property y.property r.some).2.2
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ e f => exact .trans _ _ _ e f

def Comparison.pi₀ (Q : Comparison P o W) :
    Quotient (sourceEq o W k) → Quotient (targetEq P W) :=
  Quotient.map Q.toRight (Q.respects)

omit [CharZero k] in
theorem connected {a b : Left o W k} (h : (sourceEq o W k).r a b) :
    Connected o W a.val b.val := by
  change Relation.EqvGen (fun a b : Left o W k => Nonempty (Step o W a.val b.val)) a b at h
  induction h with
  | rel x y r => exact .rel _ _ r
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ e f => exact .trans _ _ _ e f

theorem Comparison.reflects (Q : Comparison P o W)
    (inj : Function.Injective Q.pi₀) {x y : LP k I} {a b : Arrays P}
    (hx : Point o W x) (hy : Point o W y)
    (ha : Q.vertex x = a) (hb : Q.vertex y = b)
    (h : Joined P .even (W:ℤ) a b) : Connected o W x y := by
  let X : Left o W k := ⟨x,hx⟩
  let Y : Left o W k := ⟨y,hy⟩
  have e : Q.pi₀ (Quotient.mk _ X) = Q.pi₀ (Quotient.mk _ Y) := by
    change Quotient.mk (targetEq P W) (Q.toRight X) = Quotient.mk _ (Q.toRight Y)
    apply Quotient.sound
    change Relation.EqvGen (Edge P .even (W:ℤ)) (Q.vertex x) (Q.vertex y)
    rw [ha,hb]
    exact h.2.2
  exact connected (a:=X) (b:=Y) (Quotient.exact (inj e))

#print axioms Comparison.respects
#print axioms Comparison.pi₀
#print axioms connected
#print axioms Comparison.reflects
end PolyComparison
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
