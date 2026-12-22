import HigherReconstruction.PeifferCanonicalAngularEndpointRead31
import HigherReconstruction.HHAngularCFDictionary
import HigherReconstruction.OddRoofDRRecognition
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
open PolyComparison
namespace Stokes
open Finset
namespace Configuration

open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.BarCoderivation
variable [LinearOrder K] (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I)

open LinearRoof
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.DiagonalMixed

/-- The same analytic CF family on both residual spaces, with exactly
the published polynomial A.5 specializations and the DR simplicial input.
The graph route is the actual all-arity unmarked route. Neither a second
formality map nor an endpoint-read hypothesis is accepted here. -/
theorem contact_of_published_graph31
    {J' : Type} [Fintype J'] [DecidableEq J']
    (o' : Weight.Labels J') (Q : Palette k J')
    {f : MvPowerSeries I k} {g : MvPowerSeries J' k} {d : Bool}
    (src : Unsuspend.PropositionA5 A o P) (tgt : Unsuspend.PropositionA5 A o' Q)
    (dr : HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.DR.Simplicial.Equivalences k I)
    (cos : Graph.COS41.{0,0} k)
    (large : 3*((Fintype.card I : ℤ)+1) < (W : ℤ))
    (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3)
    (hg : g ∈ IsLocalRing.maximalIdeal (MvPowerSeries J' k)^3)
    (q : ((Cubic.selected A o P).geometry.family P).GraphRoute
      ((Cubic.selected A o' Q).geometry.family Q) f g d) :
    Characteristic.K.HExt.Polar.Contact f g := by
  let C := Cubic.selected A o P
  let D := Cubic.selected A o' Q
  have hs : C.PolynomialIdentity := (polynomial_iff A o P).mp ((Unsuspend.dictionary A o P).mp src)
  have ht : D.PolynomialIdentity := (polynomial_iff A o' Q).mp ((Unsuspend.dictionary A o' Q).mp tgt)
  obtain ⟨ds,df⟩ :=
    HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.DR.Simplicial.consume dr
  have hw : 1 < W := by omega
  have hW : 3 < W := by omega
  let dr₀ : DR22 P o W := df P o W
  exact graph_read_contact (C.geometry.family P) (D.geometry.family Q)
    (C.direct hw hs dr₀) (C.direct_bijective hw hs dr₀).injective
    (C.direct_pureA431 hs) (D.direct_pureA431 ht) cos q large hf hg
    (fun _ => ds) (fun L _ => C.direct_endpointRead31 hw hs dr₀ Q L hW hf hg)

#print axioms contact_of_published_graph31
end Configuration
end Stokes
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
