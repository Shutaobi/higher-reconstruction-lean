import HigherReconstruction.DiagonalSection31CFFirstActualSectorColumnWrongGrade31

/-! Filter the actual native single-First / outer μ₁ cut sum in one fixed
output exterior sector. The cut list and all Laurent indices are the
original ones. The only eliminated columns have zero polynomial on the
actual fixed-word first map, before any half-power evaluation. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded.Cut
open HigherReconstruction.ContactFormal
open HigherReconstruction.ContactFormal.HKR
open HigherReconstruction.ContactFormal.HKR.CF.Laurent
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.DiscChart.Weight (Labels)
open scoped Classical BigOperators
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable (B : Palette k I)

def printedCFFirstActualCutColumn31 (o : Labels I) (W : ℕ) (d : ℤ)
    (x : Weight.space k I W (d-1) 1) (m : List (B.S × ℤ)) (b : B.S) :
    PrintedCFFirstFiniteColumn31 B (Fin m.length) :=
  printedCFFirstActualSectorColumn31 B o W d x (fun i => (m.get i).1) b

def printedCFFirstNativeOuterMuTerm31 (o : Labels I) (W : ℕ) (d : ℤ)
    (x : Weight.space k I W (d-1) 1)
    (c : List (B.S × ℤ) × List (B.S × ℤ) × List (B.S × ℤ))
    (b : B.S) (v y : B.S × ℤ) : k :=
  let m := c.2.1
  koszulSign k ((d-1)*degree (wt true B.g) c.1) *
    (koszulSign k d * koszulSign k (cross true B.g m) *
      MvPolynomial.eval (fun i => ((m.get i).2:k)/2)
        (printedCFFirstActualCutColumn31 B o W d x m b y)) *
    (mu₁ B (c.1 ++ (y.1,2*y.2+charge true m)::c.2.2)) v

theorem printedCFFirstNativeOuterMuCutGradeFilter31 (o : Labels I) (W : ℕ) (d : ℤ)
    (x : Weight.space k I W (d-1) 1) (w : List (B.S × ℤ)) (b : B.S) (v : B.S × ℤ) :
    ((allCuts w).map fun c =>
      ∑ y ∈ (printedCFFirstActualCutColumn31 B o W d x c.2.1 b).support.filter
        (fun y => y.1=b), printedCFFirstNativeOuterMuTerm31 B o W d x c b v y).sum =
    ((allCuts w).map fun c =>
      ∑ y ∈ ((printedCFFirstActualCutColumn31 B o W d x c.2.1 b).support.filter
        (fun y => y.1=b)).filter
        (fun y => B.g b + 2*y.2 = degree B.g (c.2.1.map Prod.fst) + (d-1)),
          printedCFFirstNativeOuterMuTerm31 B o W d x c b v y).sum := by
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨l,m,r⟩ _
  let F := printedCFFirstActualCutColumn31 B o W d x m b
  let S := F.support.filter (fun y => y.1=b)
  let good := fun y : B.S × ℤ => B.g b + 2*y.2 = degree B.g (m.map Prod.fst) + (d-1)
  have he : S.filter good = S := by
    apply Finset.ext
    intro y
    constructor
    · exact fun h => (Finset.mem_filter.mp h).1
    · intro hy
      refine Finset.mem_filter.mpr ⟨hy,?_⟩
      obtain ⟨c,t⟩ := y
      have hy' : (c,t) ∈ F.support.filter (fun y => y.1=b) := hy
      have hc : c=b := (Finset.mem_filter.mp hy').2
      subst c
      by_contra hx
      have hl : List.ofFn (fun i : Fin m.length => (m.get i).1) = m.map Prod.fst := by
        simpa only [List.map_ofFn,Function.comp_def] using
          congrArg (fun w : List (B.S × ℤ) => w.map Prod.fst) (List.ofFn_get m)
      have hbad : B.g b + 2*t ≠
          degree B.g (List.ofFn (fun i : Fin m.length => (m.get i).1)) + (d-1) :=
        fun h => hx (by simpa only [good,hl] using h)
      have hz : F (b,t) = 0 :=
        printedCFFirstActualSectorColumnWrongGrade31 B o W d x (fun i => (m.get i).1) b t hbad
      exact (Finsupp.mem_support_iff.mp (Finset.mem_filter.mp hy').1) hz
  let f := printedCFFirstNativeOuterMuTerm31 B o W d x (l,m,r) b v
  change (∑ y ∈ S, f y) = ∑ y ∈ S.filter good, f y
  rw [he]

#print axioms printedCFFirstNativeOuterMuCutGradeFilter31
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded.Cut
