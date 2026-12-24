import HigherReconstruction.PaperJoins.Sec031ActualOriginalCliffordAllSourceGradings
import HigherReconstruction.PaperJoins.Sec031OriginalPhysicalCliffordProductAndMovedDifferential
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open HigherReconstruction.OddRoof.DiscChart HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.HHBarMap
open PolyComparison PolyComparison.Flow
open scoped Classical
universe u
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]

theorem originalOddSuspendedFirstClosedIffPhysicalQ2NoGrade31 {K : Type u} [Field K] [LinearOrder K]
    (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I) (j : Weight.Key I) :
    δ (dg₁ P) (Grid.index [j]) (Unsuspend.move (wt true P.g) (physicalOddCF31 A o P [j])) = 0 ↔
      Unsuspend.Q₂ (wt true P.g) 1 (Grid.index [j]) (actualOrdinaryOddProduct31 P)
        (physicalOddCF31 A o P [j]) = 0 :=
  original_physical_odd_first_closed_iff31 A o P j _ (original_physical_odd_all_graded31 A o P [j])
#print axioms originalOddSuspendedFirstClosedIffPhysicalQ2NoGrade31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
end
