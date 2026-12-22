import HigherReconstruction.MMFibre
import HigherReconstruction.MLSelected
import HigherReconstruction.DiagonalSelectedTwAllDirections

/-!
# The same signed LH law and the same actual singularity for both cuts

Only the first side's marked singularity is needed to index the mixed
transfer law.  Keep that index visible before forming either NCCR
comparison. In particular there is no occurrence of a chosen transfer,
or its output, in the input to the construction below.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Split.Direct
open PointRecovery.Morita BRTV
open ContactDescent.Small
open ResidueDual.Node.Chart (Equation Morse sqrt_neg)
open HigherReconstruction.Periodic (Cat)
universe z
variable {k h l : Type} [Field k] [Field h] [Field l]
  [CharZero k] [CharZero h] [CharZero l] [Uncountable h]
  {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {K : Type z} [Field K] [LinearOrder K]
  {R S : Type} [CommRing R] [CommRing S]
  [_root_.Algebra k R] [_root_.Algebra k S] [IsLocalRing R]
  {E : Equation k I R} {F : Equation k J S} {m : Morse k}
  {X : Cat.World.{0,1} k} {i : X.O}
  (u : BRTV.Source.Raw (E.split m) (E.chart m) X.B i)
  (d : Data E F m u.singular h l K)
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 8900

def laws : E.TransferLaws F m u h l K where
  lh := d.lh
  u₀ := d.left
  u₁ := d.right
  mixed := d.mixed
  emb := Sequential.universal d.roots
  charts := d.charts
  unit := d.unit
  adj := d.adj
  perf := d.perf
  modules := d.modules
  sq := fun _ => sqrt_neg d.roots
  G := d.G
  μ := d.μ
  scalar := d.scalar
  cf := d.cf
  ex := d.ex
  al := d.al
  cmp := d.cmp
  cos := d.cos
  dr := d.dr
  dr' := d.dr'
  ch := d.ch
  nul := d.nul

theorem fixed_lh : (laws u d).lh = d.lh := rfl

end HigherReconstruction.Characteristic.K.HExt.Polar.Split.Direct
end

noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
open HHPrimitive COS Periodic FiniteQuotient FiniteQuotient.Standard
open FiniteQuotient.Recognition FiniteQuotient.Recognition.Periodic
open D5Contact.Formal.Geometry IsLocalRing ResidueDual.Node.Chart
open Characteristic.K.HExt.Polar OneCurve.Four
set_option maxRecDepth 14000
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 255000
variable {I k R M : Type} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M]
  [CharZero k] [Fintype I] [DecidableEq I] [IsLocalRing R]
  [Module k M] [IsScalarTower k R M]
  [Module.Finite R M]

/-- Single-side enhancement and the one original module comparison,
together with its ordinary normalized comparison on the same Sing. -/
structure Common (E : Equation k I R) (M : Type) [AddCommGroup M] [Module R M]
    [Module k M] [IsScalarTower k R M] [Module.Finite R M]
    (K : Cat.Perfect.{0,1} k) (m : Morse k) where
  V : Type
  [add : AddCommGroup V]
  [mod : Module R V]
  [finite : Module.Finite R V]
  e : V ≃ₗ[R] (R × M)
  free : FreeComponent K e
  comparison : Models E free.sg free.Γ
  rep : Cat.Rep k R free.sg.O
  stable : rep.StableEnd free.sg.G
  order : rep.Takahashi free.sg.G
  norm : comparison.Normalization m

attribute [local instance] Common.add Common.mod Common.finite

namespace Common
variable {E : Equation k I R} {K : Cat.Perfect.{0,1} k} {m : Morse k} (s : Common E M K m)
def marked : BRTV.Source.Raw (E.split m) (E.chart m) s.free.sg.B (s.free.Γ (R ⧸ maximalIdeal R)) :=
  s.comparison.normalized m s.norm

theorem same : s.marked.singular = s.comparison.singular := rfl

theorem module_object : s.marked.original.identify =
    PointRecovery.Morita.Route.forward s.comparison.inclusion := rfl
end Common

variable [IsDomain R] [IsAdicComplete (maximalIdeal R) R] [IsNoetherianRing R]
namespace Order
variable (A : Order k R M)
  [Algebra k A.S] [Module A.S M] [IsScalarTower k A.S R]
  [IsScalarTower A.S R M] [IsScalarTower k A.S M]
  (G : A.Model)

/-- The two exact remaining duality comparisons. -/
structure Laws where
  ar : A.ARAt G
  ld : A.stacksAt
end Order

end HigherReconstruction.PeifferBar.Adjoined.Modifying
end

/-! Check all declared kernel dependencies in this module. -/
#print axioms HigherReconstruction.Characteristic.K.HExt.Polar.Split.Direct.laws
#print axioms HigherReconstruction.Characteristic.K.HExt.Polar.Split.Direct.fixed_lh
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.Common
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.Common.marked
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.Common.same
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.Common.module_object
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Laws
