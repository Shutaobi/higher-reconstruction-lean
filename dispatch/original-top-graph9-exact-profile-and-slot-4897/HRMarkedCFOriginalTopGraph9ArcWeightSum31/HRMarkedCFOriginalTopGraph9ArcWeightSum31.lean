import HigherReconstruction.HRMarkedCFOriginalCrossFixedArcWeight31
import HigherReconstruction.HHAngularCFMatrixFormula

/-! Actual Eq.(9) of a genuine top graph in the original affine
source basis is the same sum of literal arc tau coefficients used
at the marked codimension boundary, with the original Euler and
integration signs read from the same input profiles. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open PolyComparison PolyComparison.Flow
open scoped BigOperators Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K]
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I] {b m : ℕ}
set_option maxHeartbeats 1500000

theorem cfOriginalTopGraph9_arcWeightSum31 (A : Star.Analytic K k) (o : Weight.Labels I)
    (P : Palette k I) (j : Fin (b+1) → Weight.Key I) (w : Fin m → HigherReconstruction.OddRoof.Taylor.Prism.E P) (G : Graph b m) :
    graph9 A o P j w G =
      ((A.volumes b m).weight G * Weight.χ k (sign9 j m + eulerMove o (profile j))) •
        (∑ c : Fin (reverseSlots b m).length → Option I,
          cfActualArcFixedColourWeight31 P (stock (profile j)) (exactDegree P j w) (sample o j w)
            (cfOriginalSlotColouredArcWord31 G (reverseSlots b m) c)) := by
  rw [graph9,read_original G j (realization o P) w,cfOriginalCrossProductArcWeight_sum31,
    ← mul_smul,mul_assoc,← Weight.sign_sum]

#print axioms cfOriginalTopGraph9_arcWeightSum31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix
