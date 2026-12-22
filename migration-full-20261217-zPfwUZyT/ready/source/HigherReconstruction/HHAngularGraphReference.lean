import HigherReconstruction.HHAngularGraphBoundary
import HigherReconstruction.HHAngularGraphComparison
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 125000
set_option linter.unusedSectionVars false
universe z
variable {K : Type z} {k I : Type} [Field K] [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b m : ℕ}
namespace Angle
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.OddLaurent
open HigherReconstruction.HHBarMap
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic
open HigherReconstruction.BarTriangular
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open PolyComparison.Flow
namespace Motion
variable {P : Palette k I} {J : Type}
open HigherReconstruction.BarCoderivation MvPolynomial
open Weight (Key)
variable {n W : ℕ} {R : Grid.Table P}
open LinearRoof
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.DiagonalMixed

variable [LinearOrder K]
namespace Charts
variable (C : Charts K P)
variable (hw : 1 < W) (h : C.PolynomialIdentity) (ext : DR222Interval P C.labels W)
  (dr : DR22 P C.labels W)

/-- The actual comparison map computed from the one signed finite program. -/
def comparison : PolyComparison.Comparison P C.labels W :=
  (C.flow hw).comparison ext.legacy (C.all_dg h hw)

include dr in
theorem bijective : Function.Bijective (C.comparison hw h ext).pi₀ :=
  (C.flow hw).component_equivalence ext.legacy dr (C.all_dg h hw) (C.quasi hw)

theorem all_mc (e : DR214Vertex P C.labels W) (hW : 3 < W)
    (h : C.PolynomialIdentity) :
    ∀ f ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3,
      MC P .even (W:ℤ) (evenPoint P ((C.geometry.family P).actual f)) := by
  intro f hf
  exact C.mc (W:=W) (by omega) hf (C.stokes _ h) hW e

variable {J' : Type} [Fintype J'] [DecidableEq J'] (Q : Palette k J')
  (L : Unary.Strict (evenWeights k I) (evenWeights k J'))
  {f : MvPowerSeries I k} {g : MvPowerSeries J' k}

theorem origin (hW : 3 < W) (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3) :
    (C.comparison hw h ext).vertex (Weight.source f) =
      evenPoint P ((C.geometry.family P).actual f) :=
  C.vertex hw hf hW

theorem target (hW : 3 < W) (hg : g ∈ IsLocalRing.maximalIdeal (MvPowerSeries J' k)^3) :
    Unary.Taylor.transfer (Unary.Taylor.linear P.evenFrame Q.evenFrame L)
      (evenPoint Q ((C.geometry.family Q).actual g)) =
      (C.comparison hw h ext).vertex (Weight.source (LaurentRoof.normalized L g)) := by
  rw [C.geometry.endpoint,C.origin hw h ext hW (normalized_order L hg)]

include h ext dr in
theorem contact_of_linked
    (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3)
    (hg : g ∈ IsLocalRing.maximalIdeal (MvPowerSeries J' k)^3)
    (large : 3*((Fintype.card I:ℤ)+1) < (W:ℤ))
    (p : Linked P Q ((C.geometry.family P).actual f)
      ((C.geometry.family Q).actual g) (W:ℤ) L) : Polar.Contact f g := by
  have hw : 1 < W := by omega
  have big : 3 < W := by omega
  apply (C.flow hw).through_star L ext.legacy dr (C.all_dg h hw) (C.quasi hw) large hf hg
  rw [C.vertex hw hf big,C.vertex hw (normalized_order L hg) big]
  have s := p.2.2
  rw [C.geometry.endpoint] at s
  exact s

include h ext dr in
theorem contact {r : Bool}
    (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3)
    (hg : g ∈ IsLocalRing.maximalIdeal (MvPowerSeries J' k)^3)
    (large : 3*((Fintype.card I:ℤ)+1) < (W:ℤ))
    (p : AngularLink (C.geometry.family P) (C.geometry.family Q) r (W:ℤ) f g) :
    Polar.Contact f g := by
  obtain ⟨U,d,_⟩ := p
  exact C.contact_of_linked h ext dr Q U hf hg large d

end Charts
#print axioms Charts.comparison
#print axioms Charts.bijective
#print axioms Charts.all_mc
#print axioms Charts.origin
#print axioms Charts.target
#print axioms Charts.contact_of_linked
#print axioms Charts.contact
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
