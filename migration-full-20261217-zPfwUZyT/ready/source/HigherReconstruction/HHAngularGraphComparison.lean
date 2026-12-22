import HigherReconstruction.HHAngularGraphGrid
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
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open PolyComparison.Flow
namespace Program
variable [LinearOrder K] {P : Palette k I} (A : Program K P) (o : Weight.Labels I)
open LinearRoof
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.DiagonalMixed

/-! No global comparison oracle. Its map on π₀ is read on the
literal angular series, and the two vertices below are *equalities*
of all arrays before passage to components. The DG identities and
two named Dolgushev–Rogers inputs remain explicit. -/
variable {W : ℕ} (hw : 1 < W) (ext : DR214 P o W) (d : (A.series o hw).DG o)
    (dr : DR22 P o W) (hW : 3 < W)

def comparison : PolyComparison.Comparison P o W :=
  (A.series o hw).comparison ext d

include dr in
theorem bijective :
    Function.Bijective (A.comparison o hw ext d).pi₀ :=
  (A.series o hw).component_equivalence ext dr d (A.quasi o hw)

include hW in
theorem origin {f : MvPowerSeries I k}
    (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3) :
    (A.comparison o hw ext d).vertex (Weight.source f) =
      evenPoint P ((A.geometry.family P).actual f) :=
  A.star o hw hW hf

variable {J : Type} [Fintype J] [DecidableEq J] (R : Palette k J)
  (L : Unary.Strict (evenWeights k I) (evenWeights k J))
  {f : MvPowerSeries I k} {g : MvPowerSeries J k}

include hW in
theorem target (hg : g ∈ IsLocalRing.maximalIdeal (MvPowerSeries J k)^3) :
    Unary.Taylor.transfer (Unary.Taylor.linear P.evenFrame R.evenFrame L)
      (evenPoint R ((A.geometry.family R).actual g)) =
      (A.comparison o hw ext d).vertex (Weight.source (LaurentRoof.normalized L g)) := by
  rw [A.geometry.endpoint,A.origin o hw ext d hW (normalized_order L hg)]

include hw ext d dr in
theorem from_linked
    (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3)
    (hg : g ∈ IsLocalRing.maximalIdeal (MvPowerSeries J k)^3)
    (large : 3*((Fintype.card I:ℤ)+1) < (W:ℤ))
    (h : Linked P R ((A.geometry.family P).actual f)
      ((A.geometry.family R).actual g) (W:ℤ) L) :
    Polar.Contact f g := by
  have t := h.2.2
  rw [A.geometry.endpoint] at t
  exact (A.pure o W).contact hw (A.certified o W) (A.first o W) hf L ext dr d large hg t

include hw ext d dr in
theorem contact {r : Bool}
    (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3)
    (hg : g ∈ IsLocalRing.maximalIdeal (MvPowerSeries J k)^3)
    (large : 3*((Fintype.card I:ℤ)+1) < (W:ℤ))
    (h : AngularLink (A.geometry.family P) (A.geometry.family R) r (W:ℤ) f g) :
    Polar.Contact f g := by
  obtain ⟨U,h',_⟩ := h
  exact A.from_linked o hw ext d dr R U hf hg large h'

#print axioms comparison
#print axioms bijective
#print axioms origin
#print axioms target
#print axioms from_linked
#print axioms contact

end Program
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
