import HigherReconstruction.PaperJoins.Sec031OriginalAllArityBothCF7SidesOnDoubledEvenGround
import HigherReconstruction.PaperJoins.Sec031ActualOriginalEvenCFSevenOverAllLaurentSourceAndGround
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.DiscChart HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open scoped Classical BigOperators
universe u
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {K : Type u} [Field K] [LinearOrder K]

open HigherReconstruction.HHBarMap
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open PolyComparison PolyComparison.Flow





/-- No hypothesis on any source or ground exponent. The odd ground word
here is doubled: this theorem does not claim that restriction detects
the value on a word containing an odd Laurent exponent. -/
theorem original_odd_CF7_on_all_doubled_ground_all_Laurent_sources31
    (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I)
    (h : Unsuspend.PropositionA5 A o P) {n : ℕ} (hn : 0<n)
    (j : Fin n→Weight.Key I) (w : List (E P)) :
    actual_odd_post_seven31 A o P j (w.map twice)=
      Unsuspend.pre (physicalOddCF31 A o P) (Grid.CFSource.B o k) j (w.map twice) := by
  obtain ⟨a,b⟩ := original_CF7_both_physical_sides_embed31 A o P j
  have l := a w
  have r := b w
  have z : koszulSign k (0:ℤ)=1 := rfl
  rw [deg_zero,zero_add,z,one_smul] at l r
  rw [←l,←r,original_even_CF7_all_integral_aerial_and_ground31 A o P h hn j]

#print axioms original_odd_CF7_on_all_doubled_ground_all_Laurent_sources31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
end
