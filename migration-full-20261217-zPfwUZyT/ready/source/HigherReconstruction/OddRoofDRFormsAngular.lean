import HigherReconstruction.OddRoofDRAngularCertificate
import HigherReconstruction.OddRoofDRFormsUnique

/-! Bind the completed row to the actual geometric angular certificate.
The caller supplies the polynomial identity, not a second Taylor object,
a comparison of rows, a choice of symmetry or a chosen isomorphism. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration
open Grid.Sym.Power.Slice.Indexed Collector.TargetInvariant.SumLength
open scoped TensorProduct
set_option Elab.async false
set_option maxHeartbeats 730000
set_option synthInstance.maxHeartbeats 150000

universe z
variable {K : Type z} [Field K] [LinearOrder K]
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {W n r : ℕ} (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I)
  (hw : 1 < W) (hA : Configuration.A5 A o P) (p e : Fin r → ℤ) (h : 0<r)
local notation "cert" => angular_certificate_A5 A o P hw hA

theorem angular_completed_taylor_iff
    (x : ∀ i, (coded ((Cubic.selected A o P).flow hw) p h).Inputs e n i) (y : (coded ((Cubic.selected A o P).flow hw) p h).Outputs n) :
    y = (coded ((Cubic.selected A o P).flow hw) p h).complete p e n x ↔
      ∀ m : ℕ, ∃ Z, IsTaylorLevel ((Cubic.selected A o P).flow hw) p e (cert).swap h m n Z ∧
        y.val m = Z (fun i => (x i).val m) :=
  completed_taylor_iff ((Cubic.selected A o P).flow hw) p e (cert).swap h x y

theorem angular_positive_taylor (x : ∀ i, Full k I W p i) (m : ℕ) :
    (coded ((Cubic.selected A o P).flow hw) p h).raw m (fun i => Weight.window k I W (p i+1) m (x i)) =
      (layer P .even (W:ℤ) ((∑ i, p i)+1) m).mkQ (positiveRead ((Cubic.selected A o P).flow hw) p (cert).swap h x) :=
  coded_read ((Cubic.selected A o P).flow hw) p (cert).swap h x m

#print axioms angular_completed_taylor_iff
#print axioms angular_positive_taylor
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
