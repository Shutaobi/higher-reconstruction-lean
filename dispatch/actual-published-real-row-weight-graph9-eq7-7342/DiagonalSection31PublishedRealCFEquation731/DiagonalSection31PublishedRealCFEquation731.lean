import HigherReconstruction.DiagonalSection31PublishedRealCFGraph931
import HigherReconstruction.HHAngularCFIntrinsicScalar

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix.Intrinsic
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open HigherReconstruction.OddRoof.DiscChart
open PolyComparison.Flow
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The real ordered printed graph table. The empty Taylor row is
the actual product. Nonempty rows sum exactly the admissible, fixed
orientation (9) graph atoms, not an arbitrary table's coefficients. -/
def publishedRealCFMeasured31 (o : Weight.Labels I) (P : Palette ℝ I) :
    Grid.Table P
  | [] => Unsuspend.μ P
  | a::l => fun ws => P.basic.repr (∑ s : Top l.length ws.length,
      publishedRealCFGraph9_31 o P (b:=l.length) (a::l).get ws.get
        (preferred l.length ws.length s))

theorem publishedRealCFMeasured_eq31 (o : Weight.Labels I) (P : Palette ℝ I) :
    publishedRealCFMeasured31 o P = measured Star.actualRealAnalytic31 o P preferred := by
  funext js
  cases js with
  | nil => simp only [publishedRealCFMeasured31, measured, if_pos rfl]
  | cons a l =>
    funext ws
    simp only [publishedRealCFMeasured31, measured, List.cons_ne_nil, if_false, matrixRows,
      publishedRealCFGraph9_eq31]

/-- The named external Cattaneo--Felder A.4/A.5 input: their real
polynomial Eq. (7) on the actual printed A.8/(9) weights, with the
fixed admissible orientation and polynomial tensor source. -/
def PublishedRealCFEquation7_31 (o : Weight.Labels I) : Prop :=
    Equation7 (publishedRealCFMeasured31 o (Unsuspend.Scalar.palette (k:=ℝ) o)) o

theorem actualRealNormalizedInput_of_publishedEquation7_31 (o : Weight.Labels I)
    (h : PublishedRealCFEquation7_31 o) :
    NormalizedInput Star.actualRealAnalytic31 o := by
  refine ⟨Star.actualRealAnalytic_scalar31, ?_⟩
  rw [← publishedRealCFMeasured_eq31]
  exact h

#print axioms publishedRealCFMeasured_eq31
#print axioms actualRealNormalizedInput_of_publishedEquation7_31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix.Intrinsic
end
