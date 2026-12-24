import HigherReconstruction.PaperJoins.Sec031OriginalPhysicalFirstRowInAllPermittedTails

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

open HigherReconstruction.HHBarMap
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open PolyComparison PolyComparison.Flow

universe u
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {K : Type u} [Field K] [LinearOrder K]



/-- Both the original physical graph and the specified literal even HKR
appear exactly once in this signature; its named predicate unfolds to the full
seven-piece kernel-checked statement, not an existential or a substitute. -/
theorem original_moved_HKR_on_every_actual_filtered_fibre31
    (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I)
    (j : Weight.Key I) (M s : ℤ) (hs : s≤ -M*intChange j+extChange j) :
    literalClosedFilteredFibre31 P (Grid.index [j]) M s
      (Unsuspend.move (wt true P.g) (physicalOddCF31 A o P [j])) (Cut.singleton P o j) :=
  literalClosedFilteredFibre31.of_original_fibre P (Grid.index [j]) M s
    (Unsuspend.move (wt true P.g) (physicalOddCF31 A o P [j])) (Cut.singleton P o j)
    (actual_first_singleton_mem_every_permitted_tail31 A o P j M s hs)
    (genuine_original_closed_HKR_and_specified_even_fibre31 A o P j)

#print axioms original_moved_HKR_on_every_actual_filtered_fibre31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
end
