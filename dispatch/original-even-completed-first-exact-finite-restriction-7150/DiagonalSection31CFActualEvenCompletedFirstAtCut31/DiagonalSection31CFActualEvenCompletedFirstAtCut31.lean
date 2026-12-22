import HigherReconstruction.DiagonalSection31CFActualUnrestrictedEvenCutFirstPiece31
import HigherReconstruction.HHAngularGraphAnalytic

/-! At weight c > 0, evaluate the original completed E₀ first on the
literal ordinary HKR cut. W is the original completion width; no
replacement of the completed source or the first Taylor is made. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor.Prism (Arrays)
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.ContactFormal.HKR.CF.Array (evenSliceSigned31)
open HigherReconstruction.OddRoof.DiscChart.Weight (Labels)
open Stokes.Configuration Stokes.Configuration.Unsuspend
universe z
variable {K : Type z} {k I : Type} [Field K] [LinearOrder K]
  [Field k] [CharZero k] [Fintype I] [DecidableEq I]

theorem printedCFActualEvenCompletedFirstAtCut31 (A : Star.Analytic K k)
    (o : Labels I) (P : Palette k I) {W : ℕ} (hW : 1 < W) (d a e : ℤ)
    (hc : 1 ≤ -(W:ℤ)*a+e) (x : (Cut.source k I e ({a} : Set ℤ)).X d) :
    ((Cubic.selected A o P).flow hW).first (d-1)
      (Cut.unrestrictedSourcePoly31 o W d a e x).val =
    (evenSliceSigned31 P d a e ((Cut.first P e ({a} : Set ℤ)).app d x)).val := by
  let C := Cubic.selected A o P
  let c := -(W:ℤ)*a+e
  let q := Cut.unrestrictedSourcePoly31 o W d a e x
  let q₁ : HigherReconstruction.OddRoof.DiscChart.Weight.space k I W (d-1) 1 :=
    ⟨q.val,HigherReconstruction.OddRoof.DiscChart.Weight.space_mono hc q.property⟩
  have same := Grid.same hW (C.certified W) (C.first W)
  have first : (C.flow hW).first (d-1) q.val = Cut.firstPiece P o W 1 d q₁ := same d q₁
  exact first.trans ((Cut.firstPiece_share P o W q₁ q rfl).trans
    (Cut.unrestrictedEvenCutFirstPiece31 P o W d a e x))

#print axioms printedCFActualEvenCompletedFirstAtCut31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
