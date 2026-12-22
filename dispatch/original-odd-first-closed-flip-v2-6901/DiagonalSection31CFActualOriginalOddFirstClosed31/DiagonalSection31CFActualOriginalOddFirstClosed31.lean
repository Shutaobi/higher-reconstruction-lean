import HigherReconstruction.DiagonalSection31CFActualFixedGridUnaryRead31
import HigherReconstruction.DiagonalSection31CFActualOriginalOddGridEquation31

/-! On each genuine positive filtered source component the unary
section lands in cycles of the actual fixed odd Hochschild complex. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.OddRoof.Taylor.Prism (E Arrays)
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.OddRoof.DiscChart.Weight (Key Labels)
open Stokes.Configuration Stokes.Configuration.Unsuspend
universe z
variable {K : Type z} {k I : Type} [Field K] [LinearOrder K]
  [Field k] [CharZero k] [Fintype I] [DecidableEq I]


open scoped BigOperators



open HigherReconstruction.OddRoof.Taylor.Prism (dAt tail)

theorem printedCFOriginalOddFirstClosed31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) {W : ℕ} (hW : 1 < W)
    (h : Stokes.Configuration.Unsuspend.PropositionA5 A o P)
    {r p : ℤ} {x : HigherReconstruction.ContactFormal.Series.Poly k I} (hr : 1 ≤ r)
    (hx : x ∈ HigherReconstruction.OddRoof.DiscChart.Weight.space k I W p r) :
    let y := Grid.extend hW (printedCFOriginalGridTable31 A o P true) [(p,x)]
    y ∈ tail P .fixed W r p ∧ dAt P .fixed p y = 0 := by
  intro y
  have hnil := printedCFOriginalGridTable_nil31 A o P true
  have hbound : Bound W r ([(p,x)] : Word k I) := Bound.one hx hr
  have hlist : List.ofFn (fun _ : Fin 1 => (p,x)) = [(p,x)] := by simp [List.ofFn_succ]
  have hz := printedCFOriginalOddGridEquation31 A o P hW h (fun _ : Fin 1 => (p,x))
    (hlist.symm ▸ hbound)
  constructor
  · have ht := printedCFOriginalOddGridExtendTail31 A o P hW hbound
    rw [out_one] at ht
    exact ht
  · exact (Grid.fixedRawUnaryRead31 hW hnil o p x).symm.trans hz

#print axioms printedCFOriginalOddFirstClosed31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
