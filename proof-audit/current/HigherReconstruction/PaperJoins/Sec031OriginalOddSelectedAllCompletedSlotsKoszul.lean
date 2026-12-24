import HigherReconstruction.PaperJoins.Sec031ActualCompletedOddTaylorWithFullRestrictionAndSourceKoszul
import HigherReconstruction.OddRoofSymContact
import HigherReconstruction.OddRoofDRSelected
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.OddRoof.Taylor.Prism HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open PolyComparison PolyComparison.Flow
universe u
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I] [CharZero k]
variable {K : Type u} [Field K] [LinearOrder K]

/-- Symmetry of the selected positive completed odd Taylor term itself, not a caller
assumption on the even map: the true labelled source average gives every flip.
This proof is independent of all Stokes equations and thus noncircular. -/
theorem genuine_original_odd_completed_Taylor_permits_any_adjacent_graded_source_exchange31
    (A:Star.Analytic K k) (o:Weight.Labels I) (P:Palette k I) {W:ℕ} (hw:1<W)
    (l r:Word k I) (x y:Letter k I) (h:Stage.Shift.admissible W (l++x::y::r)) :
    originalCompletedOddTaylor31 ((Cubic.selected A o P).flow hw) (l++x::y::r)=
      Weight.χ k (x.1*y.1) • originalCompletedOddTaylor31 ((Cubic.selected A o P).flow hw) (l++y::x::r) := by
  let C:=Cubic.selected A o P
  have sym : (C.flow hw).Swap :=
    Grid.Flip.swap hw (Grid.Sym.flip (C.program.table C.labels) W) (C.certified W)
  exact originalCompletedOddTaylorHasKoszulExchange31 (C.flow hw) ((Stage.Shift.swap_iff _).mpr sym)
    l r x y h

#print axioms genuine_original_odd_completed_Taylor_permits_any_adjacent_graded_source_exchange31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
end
