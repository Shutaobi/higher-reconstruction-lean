import HigherReconstruction.DiagonalSection31CFActualTwoTaylorOddCutSum31
import HigherReconstruction.DiagonalSection31OriginalOneBraceScalarCuts31

/-! The actual odd native brace of two higher Taylor components, at a
single original output letter, with the original ordered allCuts list.
Every row comes from its actual finite symbolic support. Only the common
whole-word crossing is pulled outside the list; the original local
suspended prefix sign is retained at every cut. -/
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
variable {K : Type z} {k I J : Type} [Field K] [LinearOrder K]
  [Field k] [CharZero k] [Fintype I] [DecidableEq I]


open scoped BigOperators





def printedCFTwoTaylorOddCutDephased31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (a b c d : Key I)
    (u : List (E P) × List (E P) × List (E P)) (v : P.S) (t : ℤ) : k :=
  koszulSign k (Grid.index [c,d] * origin P.g u.1) *
    (∑ y ∈ (printedCFTwoTaylorColumn31 A o P c d (fun i => (u.2.1.get i).1)).support,
      printedCFTwoTaylorOddCutUnsigned31 A o P a b c d u.1 u.2.1 u.2.2 y v t)

theorem printedCFTwoTaylorOddBraceAt31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (a b c d : Key I) (w : List (E P)) (v : P.S) (t : ℤ) :
    HigherReconstruction.OddRoof.Taylor.brace (wt true P.g) (printedCFTwoTaylorHalf31 A o P a b)
        [(Grid.index [c,d],printedCFTwoTaylorHalf31 A o P c d)] w (v,2*t+charge true w) =
      koszulSign k (cross true P.g w) *
        ((HigherReconstruction.OddRoof.Taylor.allCuts w).map fun s =>
          printedCFTwoTaylorOddCutDephased31 A o P a b c d s v t).sum := by
  rw [HigherReconstruction.OddRoof.Taylor.originalOneBraceScalarCuts31]
  calc
    _ = ((HigherReconstruction.OddRoof.Taylor.allCuts w).map fun s =>
        koszulSign k (cross true P.g w) *
          printedCFTwoTaylorOddCutDephased31 A o P a b c d s v t).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      rintro ⟨l,m,r⟩ hcut
      have hw := HigherReconstruction.OddRoof.Taylor.cuts_eq hcut
      have h := printedCFTwoTaylorOddCutSumAt31 A o P a b c d l m r v t
      dsimp only at h
      rw [hw] at h
      simpa only [printedCFTwoTaylorOddCutDephased31,Finsupp.linearCombination_apply,
        Finsupp.sum,Finsupp.finset_sum_apply,Finsupp.smul_apply,smul_eq_mul,
        HigherReconstruction.BarMarked.koszulSign_add,mul_assoc] using h
    _ = _ := by
      let s := koszulSign k (cross true P.g w)
      let f := fun z : List (E P) × List (E P) × List (E P) =>
        printedCFTwoTaylorOddCutDephased31 A o P a b c d z v t
      have h (L : List (List (E P) × List (E P) × List (E P))) :
          (L.map (fun z => s*f z)).sum = s*(L.map f).sum := by
        induction L with
        | nil => simp
        | cons z L ih => simp only [List.map_cons,List.sum_cons,ih,mul_add]
      exact h _

#print axioms printedCFTwoTaylorOddBraceAt31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
