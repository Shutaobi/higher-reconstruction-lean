import HigherReconstruction.KEBack
import HigherReconstruction.KDMarked
import HigherReconstruction.PeifferOrdEnhanced

/-!
# Unmarked geometric inputs to the literal Booth component
V may be Λe, with its evaluation equivalence, or R×M after the named
geometric identification. No presentation at M, H⁰ label, or additional
dg zigzag between fQ and M is an input.
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined
open HHPrimitive COS Periodic FiniteQuotient FiniteQuotient.Standard
open Periodic.Cat Periodic.Cat.DG
universe u v
set_option maxHeartbeats 1300000
set_option maxRecDepth 5800
set_option synthInstance.maxHeartbeats 130000
variable {k T M V : Type u} [Field k] [CommRing T] [Algebra k T]
  [AddCommGroup M] [Module T M] [Module.Finite T M] [Module k M] [IsScalarTower k T M]
  [AddCommGroup V] [Module T V] [Module.Finite T V]

structure FreeComponent (K : Cat.Perfect.{u,v} k) (e : V ≃ₗ[T] (T × M)) where
  perf : Cat.World.{u,v} k
  sg : Cat.World.{u,v} k
  Γ : ∀ (N : Type u) [AddCommGroup N] [Module T N] [Module.Finite T N], sg.O
  image : ExactImage T sg.G Γ
  reps : ExactImage.Covers T sg.G Γ
  free : sg.G.IsZero (Γ T)
  shifts : sg.G.Shifts
  cones : sg.G.Cones
  model : Cat.DG.Model perf.B
  f : perf.O → sg.O
  F : Cat.Functor perf.G sg.G f
  Q : perf.O
  gen : perf.G.Generator Q
  arrow : Strict perf.B sg.B F
  src : Edge (full ((C T M).data k)) (perf.B.endDG Q)
  comparison : arrow.Comparison src
  column : sg.G.Iso (f Q) (Γ V) 0
  universal : model.Target sg.B (f Q)
  keller : K.Keller model Q

namespace FreeComponent
variable {K : Cat.Perfect.{u,v} k} {e : V ≃ₗ[T] (T × M)} (r : FreeComponent K e)

abbrev endpoint := r.sg.B.endDG (r.f r.Q)

def booth : Booth (full ((C T M).data k)) r.endpoint :=
  r.arrow.literal r.src r.comparison

def reduced : r.sg.G.Iso (r.f r.Q) (r.Γ M) 0 :=
  r.image.forgetColumn r.free e r.column

def comparisonAt : Presentation r.booth r.perf.B r.sg.B r.F r.Q (r.Γ M) :=
  r.arrow.originalAt r.src r.gen r.comparison r.reduced

theorem arrow_eq : r.comparisonAt.arrow = r.arrow := rfl

variable {S : AlgebraDG k} (z : Zigzag S (r.sg.B.endDG (r.Γ M)))

def fromReduced : Zigzag S r.endpoint :=
  Interval.across r.sg.B r.reduced.back0 z

theorem fromReduced_H (j : ℤ) (x : H S j) :
    r.comparisonAt.target.equiv j ((r.fromReduced z).equiv j x) = z.equiv j x :=
  r.arrow.across_return r.src r.gen r.comparison r.reduced z j x

def onCoefficients : Prop := r.image.OnRegular e r.column r.src (G₀:=r.F)

theorem zero_read (h : r.onCoefficients) (x : H (full ((C T M).data k)) 0) :
    r.sg.B.cohom (r.Γ M) (r.Γ M) 0
      (r.comparisonAt.target.equiv 0 (r.booth.xi.onH 0 x)) =
    r.image.stableClass ((actual k).symm (fullH0 ((C T M).data k) x)) :=
  r.image.marked_class r.free e r.column r.arrow r.src r.gen r.comparison
    (r.image.on_regular e r.column r.arrow r.src r.comparison h) x

#print axioms comparisonAt
#print axioms fromReduced_H
#print axioms zero_read
end FreeComponent
end HigherReconstruction.PeifferBar.Adjoined
