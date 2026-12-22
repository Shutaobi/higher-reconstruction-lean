import HigherReconstruction.DiagonalSection31CFActualTwoRowWave31
import HigherReconstruction.DiagonalSection31OriginalOneBraceScalarCuts31
import HigherReconstruction.HHAngularGraphOperator

/-! One original ordered ground cut for two genuine higher CF Taylor
operations. Both aerial pairs stay fixed. This is a coefficient read of
the suspended insertion, not a change to the CF polarization. -/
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

def printedCFTwoTaylorSignedCut31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (a b c d : Key I)
    (l m r : List (Track J (E P))) (u : Var J) : L P :=
  koszulSign k (Grid.index [c,d] * degree (wt false P.g) (l.map (readG u))) •
    Finsupp.linearCombination k
      (fun z => TaylorAt A o P [a,b] (l.map (readG u) ++ z::r.map (readG u)))
      (TaylorAt A o P [c,d] (m.map (readG u)))

theorem printedCFTwoTaylorSignedCutAt31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (a b c d : Key I)
    (l m r : List (Track J (E P))) (u : Var J) (y : E P) :
    printedCFTwoTaylorSignedCut31 A o P a b c d l m r u y =
      koszulSign k (Grid.index [c,d] * degree (wt false P.g) (l.map (readG u))) *
        (∑ z ∈ (TaylorAt A o P [c,d] (m.map (readG u))).support,
          TaylorAt A o P [c,d] (m.map (readG u)) z *
            TaylorAt A o P [a,b] (l.map (readG u) ++ z::r.map (readG u)) y) := by
  simp only [printedCFTwoTaylorSignedCut31,Finsupp.linearCombination_apply,Finsupp.sum,
    Finsupp.smul_apply,smul_eq_mul,Finsupp.finset_sum_apply]

theorem printedCFTwoTaylorActualBraceAt31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (a b c d : Key I) (w : List (Track J (E P))) (u : Var J) (y : E P) :
    HigherReconstruction.OddRoof.Taylor.brace (wt false P.g) (TaylorAt A o P [a,b])
        [(Grid.index [c,d],TaylorAt A o P [c,d])] (w.map (readG u)) y =
      ((HigherReconstruction.OddRoof.Taylor.allCuts w).map fun t =>
        printedCFTwoTaylorSignedCut31 A o P a b c d t.1 t.2.1 t.2.2 u y).sum := by
  rw [HigherReconstruction.OddRoof.Taylor.originalOneBraceScalarCuts31,
    HigherReconstruction.OddRoof.Taylor.cuts_map,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨l,m,r⟩ _
  exact (printedCFTwoTaylorSignedCutAt31 A o P a b c d l m r u y).symm

theorem printedCFTwoTaylorSignedCutWave31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (a b c d : Key I) (l m r : List (Track J (E P))) :
    Wave P (tally (l ++ (m ++ r))) (printedCFTwoTaylorSignedCut31 A o P a b c d l m r) := by
  have ha := printedCFTwoTaylorOperator31 (J:=J) A o P a b
  have hb := printedCFTwoTaylorOperator31 (J:=J) A o P c d
  have hr := ha.insertion hb l m r
  simp only [zero_add] at hr
  have hsign (u : Var J) :
      koszulSign k (Grid.index [c,d] * degree (wt false P.g) (l.map (readG u))) =
        koszulSign k (Grid.index [c,d] * degree (wt false P.g) (l.map (readG (0 : Var J)))) :=
    ((Stable.fixed (J:=J) (Grid.index [c,d])).mul (Stable.word l)).sign u
  change Wave P (tally (l ++ (m ++ r))) (fun u =>
    koszulSign k (Grid.index [c,d] * degree (wt false P.g) (l.map (readG u))) •
      Finsupp.linearCombination k
        (fun z => TaylorAt A o P [a,b] (l.map (readG u) ++ z::r.map (readG u)))
        (TaylorAt A o P [c,d] (m.map (readG u))))
  simp only [hsign]
  exact hr.mul _

#print axioms printedCFTwoTaylorSignedCutAt31
#print axioms printedCFTwoTaylorActualBraceAt31
#print axioms printedCFTwoTaylorSignedCutWave31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
