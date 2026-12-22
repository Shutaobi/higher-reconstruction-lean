import HigherReconstruction.HRMarkedCFActualFactorValues31
import HigherReconstruction.HRMarkedCFActualFactorOccurrencesLiteral31
import HigherReconstruction.HHAngularCFMatrixFormula

/-! The new actual factor values are the values in the same original
Cubic tensor and Cross.Matrix.graph9. Source binding/stock consumption,
ground suspension and all graph signs remain explicit. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open PolyComparison PolyComparison.Flow
open Motion.Stokes.Configuration
open scoped BigOperators Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K] {k I : Type}
    [Field k] [CharZero k] [Fintype I] [DecidableEq I] {b m : ℕ}

theorem cfActualFactorTensor9_read31 (P : Palette k I) (o : Weight.Labels I)
    (j : Fin (b+1) → Weight.Key I) (w : Fin m → HigherReconstruction.OddRoof.Taylor.Prism.E P) (μ : Measure K k b m)
    (G : Graph b m) (c : Colour b m I) :
    Cubic.tensor P o j w μ G c =
      (μ.weight G * ((cfActualFactorOccurrences31 (Factor.graph G) c : k) *
        Weight.χ k (eulerMove o (profile j) + Motion.Stokes.Configuration.exponent G c (exactDegree P j w)))) •
        cfActualFactorValues31 P (Factor.graph G) c (sample o j w) := by
  rw [cfActualFactorOccurrences_graphLiteral31,cfActualFactorValues_graph31]
  simp only [Cubic.tensor,Cross.values,Motion.Stokes.Configuration.arrival]

theorem cfActualFactorGraph9_colourSum31 (A : Analytic K k) (P : Palette k I) (o : Weight.Labels I)
    (j : Fin (b+1) → Weight.Key I) (w : Fin m → HigherReconstruction.OddRoof.Taylor.Prism.E P) (G : Graph b m) :
    Cross.Matrix.graph9 A o P j w G =
      ∑ c : Colour b m I, Weight.χ k (CF.suspend (HigherReconstruction.OddRoof.Taylor.internal P false ∘ w)) •
        (if binds G c (profile j) then
          ((A.volumes b m).weight G * ((cfActualFactorOccurrences31 (Factor.graph G) c : k) *
            Weight.χ k (eulerMove o (profile j) + Motion.Stokes.Configuration.exponent G c (exactDegree P j w)))) •
            cfActualFactorValues31 P (Factor.graph G) c (sample o j w) else 0) := by
  rw [Cross.Matrix.graph9_eq,Cross.term_eq]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [Cross.tensor_eq,cfActualFactorTensor9_read31]

#print axioms cfActualFactorTensor9_read31
#print axioms cfActualFactorGraph9_colourSum31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace
