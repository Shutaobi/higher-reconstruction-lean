import HigherReconstruction.PeifferCanonicalPublishedGraphContact31
import HigherReconstruction.PeifferSignedAngular

/-! Feed the already specified original reconstruction read into one
actual CF graph comparison, consuming only the indicated external A.5,
DR, COS and Keller/descent statements. In particular this no longer
takes a stipulated EndpointReads or a contact assertion as input. -/

noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Chart.Equation
open Characteristic.K Characteristic.K.HExt.Polar PrimeGrowth
open Characteristic.K.HExt Characteristic.K.HExt.Unary Characteristic.K.HExt.Unary.Monomial
open Characteristic.K.HExt.Unary.Monomial.Graph.Angular
open ContactDescent.Small ContactDescent.Small.Bridge
open OddRoof OddRoof.Taylor.Prism OddRoof.Taylor.Prism.LinearRoof
open LaurentRoof DiscChart.Weight PolyComparison
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.DR
universe z
variable {k I J R S : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
    (E : Equation k I R) (F : Equation k J S) (M : Morse k)
variable {K : Type} [Field K] [CharZero K] {Ω : Type z} [Field Ω] [LinearOrder Ω]
  {P : Palette K ((E.split M).normalized.residual)}
  {Q : Palette K ((F.split M).normalized.residual)}
  (ρ : Star.Analytic Ω K) (o : Labels ((E.split M).normalized.residual))
  (o' : Labels ((F.split M).normalized.residual)) {W : ℕ}
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 6000

private abbrev signedActualFamily31 {I₀ : Type} [Fintype I₀] [DecidableEq I₀]
    (A₀ : Star.Analytic Ω K) (v : Labels I₀) (T : Palette K I₀) :=
  (Cubic.selected A₀ v T).geometry.family T

theorem graph_certificate_published31
    (src : Unsuspend.PropositionA5 ρ o P) (tgt : Unsuspend.PropositionA5 ρ o' Q)
    (dr : Simplicial.Equivalences K ((E.split M).normalized.residual))
    (cos : Graph.COS41.{0,0} K)
    (large : 3*((Fintype.card (E.split M).normalized.residual : ℤ)+1) < (W : ℤ)) :
    E.GraphCertificate F M (signedActualFamily31 ρ o P) (signedActualFamily31 ρ o' Q) := by
  intro f g d hf hg q
  exact contact_of_published_graph31 (W := W) ρ o P o' Q src tgt dr cos large hf hg q

theorem residual_from_published_graph31 (ext : Universal k K)
    (ch : Moser.AffineZariski.ChevalleyOpen k)
    (nul : Moser.InverseLimit.AffineNullstellensatz k)
    (ex : Kadeishvili.{0,0} k) (step : Crossing.{0,0} k) (cmp : Uniqueness.{0,0} K)
    (src : Unsuspend.PropositionA5 ρ o P) (tgt : Unsuspend.PropositionA5 ρ o' Q)
    (dr : Simplicial.Equivalences K ((E.split M).normalized.residual))
    (cos : Graph.COS41.{0,0} K)
    (large : 3*((Fintype.card (E.split M).normalized.residual : ℤ)+1) < (W : ℤ))
    (r : E.ReadPoint F M) : E.ResidualContact F M := by
  let C := Cubic.selected ρ o P
  let D := Cubic.selected ρ o' Q
  have a : C.PolynomialIdentity := (polynomial_iff ρ o P).mp ((Unsuspend.dictionary ρ o P).mp src)
  have b : D.PolynomialIdentity := (polynomial_iff ρ o' Q).mp ((Unsuspend.dictionary ρ o' Q).mp tgt)
  exact E.graph_residual F M (signedActualFamily31 ρ o P) (signedActualFamily31 ρ o' Q)
    ext ch nul ex step cmp (C.direct_pureA431 a) (D.direct_pureA431 b)
    (E.graph_certificate_published31 F M ρ o o' src tgt dr cos large) r

#print axioms graph_certificate_published31
#print axioms residual_from_published_graph31
end HigherReconstruction.ResidueDual.Node.Chart.Equation
end
