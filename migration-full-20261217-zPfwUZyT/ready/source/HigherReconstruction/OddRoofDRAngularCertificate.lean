import HigherReconstruction.OddRoofDRMatchedOperators
import HigherReconstruction.OddRoofDRMatchedFiltration

/-! Internal certificate for the geometric angular lift, with all projections
referring to precisely the same normalized series. The cited filtered MC
theorem is neither a hypothesis nor a conclusion here. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift
open DiscChart Homogeneous.Collector Homogeneous.Collector.TargetInvariant.SumLength
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration
open Grid.Sym.Power.Slice.Indexed
open scoped TensorProduct Classical
set_option Elab.async false
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 145000
universe z
variable {K : Type z} [Field K] [LinearOrder K]
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {W : ℕ} (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I)


structure AngularCertificate (hw : 1 < W) : Prop where
  dg : ((Cubic.selected A o P).flow hw).DG o
  swap : Swap ((Cubic.selected A o P).flow hw)
  core : Core ((Cubic.selected A o P).flow hw) o
  every : Every ((Cubic.selected A o P).flow hw)
  operators : MatchedOperators o P ((Cubic.selected A o P).flow hw)
  filtration : MatchedFiltration o P ((Cubic.selected A o P).flow hw)

theorem angular_certificate (hw : 1 < W) (s : Seven (augment (Configuration.raw A o P)) o) :
    AngularCertificate A o P hw := by
  let T := (Cubic.selected A o P).flow hw
  have dg : T.DG o := selected_dg A o P hw s
  have h := (dg_iff T o).mpr dg
  have filt := selected_filtration A o P hw s
  exact ⟨dg,h.1,h.2,every_from_read T o h.1 filt.everyRead,
    selected_operators A o P hw s,filt⟩

/-- The polynomial input alone suffices. This wrapper uses the angular
weights of the chosen chart and does not stipulate a Laurent identity. -/
theorem angular_certificate_A5 (hw : 1 < W) (h : Configuration.A5 A o P) :
    AngularCertificate A o P hw :=
  angular_certificate A o P hw ((seven_iff_A5 A o P).mpr h)

#print axioms angular_certificate_A5
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift
