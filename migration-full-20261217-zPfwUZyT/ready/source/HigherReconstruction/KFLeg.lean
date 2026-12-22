import HigherReconstruction.KFReal
import HigherReconstruction.JNFrame
import HigherReconstruction.JKLeg

/-!
# Same-enhancement leg constructors for §§5.3 and 7.4
The point and split data use literally the Γ(k) and the world of
the same geometric functor. The original arrow is required only on
the single-curve nonisolated branch.
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
open HHPrimitive COS Periodic FiniteQuotient FiniteQuotient.Standard
open FiniteQuotient.Recognition FiniteQuotient.Recognition.Periodic
open D5Contact.Formal.Geometry IsLocalRing
set_option maxRecDepth 6200
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 65000
variable {k R M : Type} [Field k] [CommRing R] [Algebra k R]
  [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
  [AddCommGroup M] [Module R M]





open ResidueDual ResidueDual.Series Fibre Fibre.Frame Odd
attribute [local instance] Series.isLocal Series.isNoetherian Standard.stable_finite

namespace Order
variable (A : Order k R M) [Module.Finite R M] [Module k M] [IsScalarTower k R M]
  [IsAdicComplete (maximalIdeal R) R]
  [Algebra k A.S] [Module A.S M] [IsScalarTower k A.S R]
  [IsScalarTower A.S R M] [IsScalarTower k A.S M]
  (G : A.Model)

local notation "φ₀" => (AlgEquiv.refl : Stable R M ≃ₐ[k] Stable R M)
local notation "Q₀" => A.pack.chart
set_option maxRecDepth 14000
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 160000

open HHBarMap HHBarMap.DGSide PeriodFold MF PeifferLinear PeifferBridge TwoTerm
attribute [local instance] Period.totalRing Period.totalAlg Period.totalModule
  Period.foldRing Period.foldAlg Period.foldModule



open ResidueDual.Node.Chart
variable [CharZero k] [IsEmpty (Corner R M)]

namespace AtGenerator
variable {A G} {K : Cat.Perfect.{0,1} k}
  {V : Type} [AddCommGroup V] [Module R V] [Module.Finite R V]
  {e : V ≃ₗ[R] (R × M)} (r : AtGenerator A G K e)

variable {I : Type} [Fintype I] [DecidableEq I]
  (iw : NCCR.IW.Criterion k) (E : Equation k I R) (m : Morse k)
  (P : PointRecovery.Morita.Hoch.Panels.{0,0,1} k)
  (rep : Cat.Rep k R r.free.sg.O)
  (point : rep.Geometry r.free.sg.G (r.free.Γ (R ⧸ maximalIdeal R)))
  (split : Cat.SplitFrame P (E.split m) r.free.sg (r.free.Γ (R ⧸ maximalIdeal R)))

def nccr : NCCRLeg A G K iw E m P :=
  ⟨r.raw,r.realized iw,rep,point,split⟩

def oneCurve (original : ¬ Isolated R → OneCurve.Blocks.Provides M A.res) :
    MarkedLeg A G K iw E m P :=
  ⟨r.raw,original,r.realized iw,rep,point,split⟩

theorem nccr_booth :
    (r.nccr iw E m P rep point split).bridge.booth = r.free.booth := rfl

theorem oneCurve_bridge (original : ¬ Isolated R → OneCurve.Blocks.Provides M A.res) :
    (r.oneCurve iw E m P rep point split original).bridge =
      (r.nccr iw E m P rep point split).bridge := rfl

#print axioms nccr
#print axioms oneCurve
#print axioms nccr_booth
#print axioms oneCurve_bridge
end AtGenerator
end Order
end HigherReconstruction.PeifferBar.Adjoined.Modifying
