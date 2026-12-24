import HigherReconstruction.PaperJoins.Sec085ActualOwnBoothAtColumn
import HigherReconstruction.KDMarked

/-! This records exactly the ordinary degree-zero coefficient
naturality of the canonical Booth comparison on the literal right
column. Bijectivity of an arbitrary unmarked Booth site does NOT give
this normalization. The equality is solely on underlying ordinary
morphisms and left regular action, not on the stable read or an Over
certificate. The adapter below is internal. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
open HHPrimitive HHPrimitive.COS HHBarMap HHBarMap.DGSide Periodic
open FiniteQuotient FiniteQuotient.Standard FiniteQuotient.Recognition.Periodic
open D5Contact.Formal.Geometry PeriodFold IsLocalRing
open ResidueDual ResidueDual.Node.Chart OneCurve.Four PeifferLinear PeifferBridge TwoTerm
open PrimeGrowth.Hypersurface Characteristic.K.HExt.Polar
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 100000
variable {k R M I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable [CommRing R] [Algebra k R] [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
variable [AddCommGroup M] [Module R M] [Module.Finite R M] [Module k M] [IsScalarTower k R M]
variable {E : Equation k I R} {K : Cat.Perfect.{0,1} k} {m : Morse k}
attribute [local instance] Original.add Original.mod Original.finite
local instance : Module.Finite R (FreeComponent.Column R M) :=
  ExactImage.finiteColumn R M

def ownBoothCanonicalRegularAction85 (sa : BoothSite E M K m) : Prop :=
  ∀ a : Module.End R (R×M),
    (sa.column.transport 0
      (sa.F.atDeg sa.Q sa.Q 0
        (sa.perf.B.cohom sa.Q sa.Q 0
          (sa.src.f.onH 0 (coefficient ((C R M).data k) a))))).val =
      sa.image.map (ExactImage.regularAction a)

theorem ownBoothOnActualCoefficientsFromCanonicalRegularAction85
    (A : Order k R M) (sa : BoothSite E M K m)
    (pa : sa.Nonpositive 3) (oa : Models.Classification E sa.sg sa.Γ)
    (read : ownBoothCanonicalRegularAction85 sa) :
    (actualOwnBoothAtColumn85 A sa pa oa).onCoefficients := by
  intro a
  apply Subtype.ext
  exact read a

#print axioms ownBoothCanonicalRegularAction85
#print axioms ownBoothOnActualCoefficientsFromCanonicalRegularAction85
end HigherReconstruction.PeifferBar.Adjoined.Modifying
end
