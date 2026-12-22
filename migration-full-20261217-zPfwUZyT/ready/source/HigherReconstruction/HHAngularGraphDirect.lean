import HigherReconstruction.HHAngularGraphRestriction
import HigherReconstruction.HHAngularGraphReference
import HigherReconstruction.OddRoofVertexContact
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
variable (C : Charts K P) (hw : 1 < W) (h : C.PolynomialIdentity) (dr : DR22 P C.labels W)

/-- No need for a separate interval-comparison or a vertex input
once the literal first-operator quasi-isomorphism and the atom-level
identities are known on the selected program. -/
def direct : PolyComparison.Comparison P C.labels W :=
  (C.flow hw).comparison_direct dr (C.all_dg h hw) (C.quasi hw)

theorem direct_bijective : Function.Bijective (C.direct hw h dr).pi₀ :=
  (C.flow hw).equivalence_direct dr (C.all_dg h hw) (C.quasi hw)

include h in
theorem mc_direct (hW : 3 < W) :
    ∀ f ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3,
      MC P .even (W:ℤ) (evenPoint P ((C.geometry.family P).actual f)) := by
  intro f hf
  have hw : 1 < W := by omega
  rw [← C.vertex hw hf hW]
  exact (C.flow hw).takes_direct (C.all_dg h hw) (Weight.source_point C.labels hW hf)

variable {J' : Type} [Fintype J'] [DecidableEq J'] (Q : Palette k J')
  (L : Unary.Strict (evenWeights k I) (evenWeights k J'))
  {f : MvPowerSeries I k} {g : MvPowerSeries J' k}

theorem direct_origin (hW : 3 < W) (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3) :
    (C.direct hw h dr).vertex (Weight.source f) =
      evenPoint P ((C.geometry.family P).actual f) :=
  C.vertex hw hf hW

theorem direct_target (hW : 3 < W) (hg : g ∈ IsLocalRing.maximalIdeal (MvPowerSeries J' k)^3) :
    Unary.Taylor.transfer (Unary.Taylor.linear P.evenFrame Q.evenFrame L)
      (evenPoint Q ((C.geometry.family Q).actual g)) =
      (C.direct hw h dr).vertex (Weight.source (LaurentRoof.normalized L g)) := by
  rw [C.geometry.endpoint,C.direct_origin hw h dr hW (normalized_order L hg)]

include h dr in
theorem direct_of_linked
    (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3)
    (hg : g ∈ IsLocalRing.maximalIdeal (MvPowerSeries J' k)^3)
    (large : 3*((Fintype.card I:ℤ)+1) < (W:ℤ))
    (p : Linked P Q ((C.geometry.family P).actual f)
      ((C.geometry.family Q).actual g) (W:ℤ) L) : Polar.Contact f g := by
  have hw : 1 < W := by omega
  have big : 3 < W := by omega
  apply (C.flow hw).through_direct L dr (C.all_dg h hw) (C.quasi hw) large hf hg
  rw [C.vertex hw hf big,C.vertex hw (normalized_order L hg) big]
  have s := p.2.2
  rw [C.geometry.endpoint] at s
  exact s

include h dr in
theorem direct_contact {r : Bool}
    (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3)
    (hg : g ∈ IsLocalRing.maximalIdeal (MvPowerSeries J' k)^3)
    (large : 3*((Fintype.card I:ℤ)+1) < (W:ℤ))
    (p : AngularLink (C.geometry.family P) (C.geometry.family Q) r (W:ℤ) f g) :
    Polar.Contact f g := by
  obtain ⟨U,d,_⟩ := p
  exact C.direct_of_linked h dr Q U hf hg large d

theorem direct_from_cut {r : Bool} (a : Ordinary.Test C) (dr : DR22 P C.labels W)
    (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3)
    (hg : g ∈ IsLocalRing.maximalIdeal (MvPowerSeries J' k)^3)
    (large : 3*((Fintype.card I:ℤ)+1) < (W:ℤ))
    (p : AngularLink (C.geometry.family P) (C.geometry.family Q) r (W:ℤ) f g) :
    Polar.Contact f g :=
  C.direct_contact ((Ordinary.test_iff C).mp a) dr Q hf hg large p

end Charts
#print axioms Charts.direct
#print axioms Charts.direct_bijective
#print axioms Charts.mc_direct
#print axioms Charts.direct_origin
#print axioms Charts.direct_target
#print axioms Charts.direct_of_linked
#print axioms Charts.direct_contact
#print axioms Charts.direct_from_cut
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
