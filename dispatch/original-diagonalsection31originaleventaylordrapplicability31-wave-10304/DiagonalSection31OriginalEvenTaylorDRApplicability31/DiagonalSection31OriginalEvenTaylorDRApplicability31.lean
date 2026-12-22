import HigherReconstruction.OddRoofDRMatchedFiltration
import HigherReconstruction.DiagonalSection31DROriginalNativeTaylorFlatMap31
import HigherReconstruction.DiagonalSection31CFActualEvenCompletedDG31
import HigherReconstruction.DiagonalSection31SelectedPrimitiveRoute31
import HigherReconstruction.DiagonalSelectedComplexCall

/-! The exact ordered even Taylor arrow, with its positive filtered
certificate and actual all-simplex cut read. This is applicability data
for DR Thm. 2.2, not a proof or assumption of its conclusion. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Data
open Characteristic.K Characteristic.K.HExt.Unary Characteristic.K.HExt.Unary.Monomial
open OddRoof OddRoof.Taylor.Prism OddRoof.Taylor.Prism.LinearRoof
open LaurentRoof DiscChart.Weight PolyComparison PolyComparison.Flow
open ContactFormal.HKR.CF.Laurent.Angle Motion Motion.Stokes.Configuration
open ResidueDual.Node.Chart (fixedLabels)
open ResidueDual.Node.Chart.OneWidth
open Stage.Shift Stage.Shift.Homogeneous.Simplex HigherReconstruction.HRForms

universe z w
variable {h l : Type} [Field h] [CharZero h] [Field l] [CharZero l]
  {I : Type} [Fintype I] [DecidableEq I]
  {J : Type w} [Fintype J] {K : Type z} [Field K] [LinearOrder K]

theorem originalSelectedEvenTaylorDRApplicable31 (D : Data h I J)
    (μ : Star.Analytic K l) (scalar : l →+* h)
    (cf : Unsuspend.PropositionA5 μ (fixedLabels D.residual) (D.ordered l)) :
    let P := D.ordered h
    let o := fixedLabels D.residual
    let A := μ.changeScalar scalar
    let W := width D.residual
    let hw : 1 < W := Nat.lt_trans (by decide : (1 : ℕ) < 3) (hW D.residual)
    let T := (Cubic.selected A o P).flow hw
    let law : A5 A o P := Unsuspend.Scalar.measured_A5_change o scalar μ cf
    let cfg : Unsuspend.PropositionA5 A o P := (Unsuspend.dictionary A o P).mpr law
    let d := (Stage.Shift.dg_iff T o).mpr
      (printedCFActualEvenCompletedDG31 A o P hw cfg)
    MatchedFiltration o P T ∧
      ∀ (n m : ℕ) (x : ((polyOps h o W).flatMCSet31).obj n),
        (hochOps P W).showCut (((nativeTaylorFlatMap31 o T d.1 d.2).app n x).val.val m) =
          layerFormula o T (x.val.val m) := by
  let P := D.ordered h
  let o := fixedLabels D.residual
  let A := μ.changeScalar scalar
  let W := width D.residual
  let hw : 1 < W := Nat.lt_trans (by decide : (1 : ℕ) < 3) (hW D.residual)
  let T := (Cubic.selected A o P).flow hw
  have law : A5 A o P := Unsuspend.Scalar.measured_A5_change o scalar μ cf
  have cfg : Unsuspend.PropositionA5 A o P := (Unsuspend.dictionary A o P).mpr law
  let d := (Stage.Shift.dg_iff T o).mpr
    (printedCFActualEvenCompletedDG31 A o P hw cfg)
  have hf : MatchedFiltration o P T := selected_filtration A o P hw
    ((Grid.Sym.Power.Slice.Indexed.seven_iff_A5 A o P).mpr law)
  refine ⟨hf, ?_⟩
  intro n m x
  exact nativeTaylorFlatMap_cut31 o T d.1 d.2 n m x

#print axioms originalSelectedEvenTaylorDRApplicable31
end HigherReconstruction.Characteristic.K.HExt.Polar.Data
end
