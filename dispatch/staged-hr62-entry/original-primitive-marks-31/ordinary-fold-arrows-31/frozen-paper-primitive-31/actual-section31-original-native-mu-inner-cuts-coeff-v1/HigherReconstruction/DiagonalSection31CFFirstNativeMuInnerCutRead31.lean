import HigherReconstruction.DiagonalSection31CFFirstHalfColumnRead31
import HigherReconstruction.DiagonalSection31CFFirstActualSectorColumnWrongGrade31
import HigherReconstruction.DiagonalSection31PrintedOddMuCutCharge31
import HigherReconstruction.DiagonalSection31PrintedOddMuCutScalarPhase31

/-! Read the canonical first-column inner multiplication at one actual
ordered cut and one native output column. The real μ₁ support preserves the
whole input charge; this makes the two occurrences of the output label
literally the same. The first sign is kept exactly once. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded.Cut
open HigherReconstruction.ContactFormal
open HigherReconstruction.ContactFormal.HKR
open HigherReconstruction.ContactFormal.HKR.CF.Laurent
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.DiscChart.Weight (Labels)
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable (B : Palette k I)

def printedCFFirstActualHalfScalar31 (o : Labels I) (W : ℕ) (d : ℤ)
    (x : Weight.space k I W (d-1) 1) (w : List (B.S × ℤ)) (y : B.S × ℤ) : k :=
  koszulSign k d * printedCFFirstHalfColumn31 B w.get
    (printedCFFirstActualSectorColumn31 B o W d x (fun i => (w.get i).1) y.1) y

theorem printedCFFirstActualHalfScalar_at31 (o : Labels I) (W : ℕ) (d : ℤ)
    (x : Weight.space k I W (d-1) 1) (w : List (B.S × ℤ)) (v : B.S) (t : ℤ) :
    printedCFFirstActualHalfScalar31 B o W d x w (v,2*t+charge true w) =
      koszulSign k d * (koszulSign k (cross true B.g w) *
        MvPolynomial.eval (fun i : Fin w.length => ((w.get i).2:k)/2)
          (printedCFFirstActualSectorColumn31 B o W d x (fun i => (w.get i).1) v (v,t))) := by
  have he := printedCFFirstHalfColumn_at31 B w.get
    (printedCFFirstActualSectorColumn31 B o W d x (fun i => (w.get i).1) v) (v,t)
  rw [List.ofFn_get] at he
  exact congrArg (fun c : k => koszulSign k d*c) he

def printedCFFirstNativeMuInnerCoeff31 (o : Labels I) (W : ℕ) (d : ℤ)
    (x : Weight.space k I W (d-1) 1) (w l r : List (B.S × ℤ))
    (a b z : B.S × ℤ) (v : B.S) (t : ℤ) : k :=
  let m := l ++ z::r
  koszulSign k d * (koszulSign k (cross true B.g w + origin B.g l) *
    (printedOddMuUncrossed31 B a b) z) *
    MvPolynomial.eval (fun i : Fin m.length => ((m.get i).2:k)/2)
      (printedCFFirstActualSectorColumn31 B o W d x (fun i => (m.get i).1) v (v,t))

theorem printedCFFirstNativeMuInnerCut_at31 (o : Labels I) (W : ℕ) (d : ℤ)
    (x : Weight.space k I W (d-1) 1) {w l r : List (B.S × ℤ)} {a b z : B.S × ℤ}
    (v : B.S) (t : ℤ) (hc : (l,[a,b],r) ∈ allCuts w) (hz : z ∈ (mu₁ B [a,b]).support) :
    koszulSign k (degree (wt true B.g) l) * (mu₁ B [a,b]) z *
      printedCFFirstActualHalfScalar31 B o W d x (l++z::r) (v,2*t+charge true w) =
    printedCFFirstNativeMuInnerCoeff31 B o W d x w l r a b z v t := by
  let m := l ++ z::r
  let E := MvPolynomial.eval (fun i : Fin m.length => ((m.get i).2:k)/2)
    (printedCFFirstActualSectorColumn31 B o W d x (fun i => (m.get i).1) v (v,t))
  have hq : charge true m = charge true w := by
    change charge true (l++z::r) = _
    simpa only [List.cons_append,List.nil_append] using printedOddNativeMuCutCharge31 B hc hz
  have hread : printedCFFirstActualHalfScalar31 B o W d x m (v,2*t+charge true w) =
      koszulSign k d * (koszulSign k (cross true B.g m)*E) := by
    rw [← hq]
    exact printedCFFirstActualHalfScalar_at31 B o W d x m v t
  have hphase : koszulSign k (degree (wt true B.g) l) * (mu₁ B [a,b]) z *
        koszulSign k (cross true B.g m) =
      koszulSign k (cross true B.g w + origin B.g l) * (printedOddMuUncrossed31 B a b) z :=
    printedOddMuCutScalarPhase31 B hc hz
  change koszulSign k (degree (wt true B.g) l) * (mu₁ B [a,b]) z *
      printedCFFirstActualHalfScalar31 B o W d x m (v,2*t+charge true w) =
    koszulSign k d * (koszulSign k (cross true B.g w + origin B.g l) *
      (printedOddMuUncrossed31 B a b) z) * E
  rw [hread]
  calc
    _ = koszulSign k d * (koszulSign k (degree (wt true B.g) l) * (mu₁ B [a,b]) z *
        koszulSign k (cross true B.g m)) * E := by ring
    _ = _ := by rw [hphase]

#print axioms printedCFFirstActualHalfScalar_at31
#print axioms printedCFFirstNativeMuInnerCut_at31
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded.Cut
