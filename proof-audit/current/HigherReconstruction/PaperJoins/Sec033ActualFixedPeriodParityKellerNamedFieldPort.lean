import HigherReconstruction.PaperJoins.Sec033ActualFoldedChosenPathHomologyTransport
import HigherReconstruction.PaperJoins.Sec033ActualFoldedStrictSmithLocalData

/-! The named, field-linear literature input in Remark 3.3, *not* a
period-linear minimal-model uniqueness assumption:

Keller, math/9910179v2, Thm. 3.7 and proof 8.2 (comparison of selected
minimal models, first component induced on homology by the given
arrow), and 8.1 (invertibility of a minimal quasi-isomorphism);
Lefèvre-Hasegawa, math/0310337, Thm. 3.2.2.1 (strict unital
strictification, preserving the first component for minimal models),
as used for parity-graded models in Smith 1910.01096, Rem. 1.11.

The statement is over k, in parity degrees only. The actual chosen
folded dg arrows and chosen local Smith quasi-isomorphisms are inputs.
No Laurent balancing, fixed-period Taylor map, or right-equivalence
conclusion is a field of this external input. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Unary.Monomial.Graph
open HigherReconstruction.Characteristic.K
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.DiagonalDGA
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.BarVariation HigherReconstruction.BarMarked
open HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open KoszulModel
open scoped Classical
universe u v
variable {k : Type u} {I J : Type v} [Field k] [CharZero k]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {A B : Type (max u v)}
set_option maxHeartbeats 1000000
set_option maxRecDepth 3500

structure ActualFixedParityComparison33 {a : I→MvPowerSeries I k} {b : J→MvPowerSeries J k}
    {d : Bool} (P : ActualPeriodicDG33 (model a d)) (Q : ActualPeriodicDG33 (model b d))
    {g : A→ℤ} {h : B→ℤ} (u : A) (v : B)
    {m : List (A×ℤ)→Letters k (A×ℤ)} {r : List (B×ℤ)→Letters k (B×ℤ)}
    (M : Minimal a d (wt d g) m) (N : Minimal b d (wt d h) r)
    (path : ActualFoldedPath33
      (⟨model a d,P⟩ : ActualPeriodMarkedObject33 k)
      (⟨model b d,Q⟩ : ActualPeriodMarkedObject33 k))
    (f : List (RelativeBaseLabel33 d A)→Letters k (RelativeBaseLabel33 d B)) : Prop where
  empty : f []=0
  grade : Parity (relativeBaseGrade33 d g) (relativeBaseGrade33 d h) 0 f
  bij : Function.Bijective (unary f)
  chain : (expand f).comp (insertionBar (relativeBaseGrade33 d g) (relativeFoldArray33 d m)) =
      (insertionBar (relativeBaseGrade33 d h) (relativeFoldArray33 d r)).comp (expand f)
  strict : HHBarMap.Strict (relativeCollapseLabel33 d (u,0)) (relativeCollapseLabel33 d (v,0)) f
  HZero : ∀ x : Bucket k false (relativeBaseGrade33 d g) (-1),
      ∃ x' : (model a d).c.X 0, ∃ y' : (model b d).c.X 0,
        (nativeFoldedCoordinates33 a d 0 x').val=unary (relativeFoldArray33 d M.arrow.f) x.val ∧
        (nativeFoldedCoordinates33 b d 0 y').val=
          unary (relativeFoldArray33 d N.arrow.f) (unary f x.val) ∧
        ActualFoldedPathHZero33 path x' y'
  HOne : ∀ x : Bucket k false (relativeBaseGrade33 d g) 0,
      ∃ x' : (model a d).c.X 1, ∃ y' : (model b d).c.X 1,
        (nativeFoldedCoordinates33 a d 1 x').val=unary (relativeFoldArray33 d M.arrow.f) x.val ∧
        (nativeFoldedCoordinates33 b d 1 y').val=
          unary (relativeFoldArray33 d N.arrow.f) (unary f x.val) ∧
        ActualFoldedPathHOne33 path x' y'

def FixedPeriodParityKellerInput33 (k : Type u) [Field k] [CharZero k] (I J : Type v)
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] : Prop :=
  ∀ {A B : Type (max u v)} {a : I→MvPowerSeries I k} {b : J→MvPowerSeries J k} {d : Bool}
    (P : ActualPeriodicDG33 (model a d)) (Q : ActualPeriodicDG33 (model b d))
    {g : A→ℤ} {h : B→ℤ} {u : A} {v : B}
    {m : List (A×ℤ)→Letters k (A×ℤ)} {r : List (B×ℤ)→Letters k (B×ℤ)}
    (M : Minimal a d (wt d g) m) (N : Minimal b d (wt d h) r),
    ActualRelativeFoldedLocalData33 a d P g u m M →
    ActualRelativeFoldedLocalData33 b d Q h v r N →
    ∀ path : ActualFoldedPath33
        (⟨model a d,P⟩ : ActualPeriodMarkedObject33 k)
        (⟨model b d,Q⟩ : ActualPeriodMarkedObject33 k),
      ∃ f : List (RelativeBaseLabel33 d A)→Letters k (RelativeBaseLabel33 d B),
        ActualFixedParityComparison33 P Q u v M N path f

#print axioms FixedPeriodParityKellerInput33
end HigherReconstruction.Characteristic.K.HExt.Unary.Monomial.Graph
