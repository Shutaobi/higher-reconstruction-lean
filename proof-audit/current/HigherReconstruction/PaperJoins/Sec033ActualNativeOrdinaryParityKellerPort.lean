import HigherReconstruction.PaperJoins.Sec033ActualNativeFoldedSpanIffStored
import HigherReconstruction.PaperJoins.Sec033ActualFoldedCommonNamedKellerAndStrictRelativeRoute

/-! A semantic form of the external ordinary field-linear, strictly unital parity
minimal-model/localization theorem, plus an internal translation to the
project's coefficient interface. Both statements retain the same marked
endpoints before folding and the same strictly unital native span. The external
statement assumes neither the descent coefficient packet, a lifted
period-linear morphism, nor right-equivalence.

Named literature: Keller §3.3, §3.7 and §§8.1–8.2 (minimal models and
quasi-isomorphism isomorphisms in the homotopy category). For actual strict
unit maps into a possibly NONMINIMAL dg target, use Lefèvre-Hasegawa
Prop. 3.2.4.1, Remark 3.2.4.2 and the comparison Prop. 3.2.4.3, not just
Thm. 3.2.2.1 for minimal algebras; see also Smith Remark 1.11 for respecting
the grading. This is a Stage 1 named external hypothesis, not a proof of the
entire external strictification theorem. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Unary.Monomial.Graph
open HigherReconstruction.Characteristic.K
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.DiagonalDGA HigherReconstruction.DiagonalClasses
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.BarVariation HigherReconstruction.BarMarked
open HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open KoszulModel
open HigherReconstruction.ContactDescent.Small (FoldedCommon33 NativeCommonStrictParitySpan33)
open scoped Classical
universe u v
variable {k : Type u} [Field k] [CharZero k] {I B : Type v}
  [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
variable {A C : Type (max u v)}
set_option maxHeartbeats 1500000
set_option maxRecDepth 3500

structure NativeOrdinaryParityCommonKeller33 (k : Type u) [Field k] [CharZero k]
    (I B : Type v) [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B] : Prop where
  common : ∀ {a : I→MvPowerSeries I k} {b : B→MvPowerSeries B k}
    {d : Bool} (P : ActualPeriodicDG33 (model a d)) (Q : ActualPeriodicDG33 (model b d)),
    KoszulModel.NativeActualPeriodCompatible33 a d P →
    KoszulModel.NativeActualPeriodCompatible33 b d Q →
    (∀ n : ℤ,FiniteDimensional k (H (model a d).c n)) →
    (∀ n : ℤ,FiniteDimensional k (H (model b d).c n)) →
    (cls (model a d).c 0 ⟨(model a d).u,(model a d).du⟩ ≠ 0) →
    (cls (model b d).c 0 ⟨(model b d).u,(model b d).du⟩ ≠ 0) →
    ActualFoldedPath33
      (⟨model a d,P⟩ : ActualPeriodMarkedObject33 k)
      (⟨model b d,Q⟩ : ActualPeriodMarkedObject33 k) →
    ∃ (n₀ n₁ : ℕ) (unit : Sigma (FiniteParityBasis33 n₀ n₁)),
      Nonempty (NativeCommonStrictParitySpan33 a b d (FiniteParityBasis33 n₀ n₁) unit)
  compare : ∀ {A C : Type (max u v)} {a : I→MvPowerSeries I k} {b : B→MvPowerSeries B k}
    {d : Bool} (P : ActualPeriodicDG33 (model a d)) (Q : ActualPeriodicDG33 (model b d))
    {g : A→ℤ} {h : C→ℤ} {u : A} {v : C}
    {m : List (A×ℤ)→Letters k (A×ℤ)} {r : List (C×ℤ)→Letters k (C×ℤ)}
    (M : Minimal a d (wt d g) m) (N : Minimal b d (wt d h) r),
    ActualRelativeFoldedLocalData33 a d P g u m M →
    ActualRelativeFoldedLocalData33 b d Q h v r N →
    ∀ (n₀ n₁ : ℕ) (unit : Sigma (FiniteParityBasis33 n₀ n₁)),
      Nonempty (NativeCommonStrictParitySpan33 a b d (FiniteParityBasis33 n₀ n₁) unit) →
      ∃ f : List (RelativeBaseLabel33 d A)→Letters k (RelativeBaseLabel33 d C),
        f []=0 ∧ Parity (relativeBaseGrade33 d g) (relativeBaseGrade33 d h) 0 f ∧
        Function.Bijective (unary f) ∧
        (expand f).comp (insertionBar (relativeBaseGrade33 d g) (relativeFoldArray33 d m))=
          (insertionBar (relativeBaseGrade33 d h) (relativeFoldArray33 d r)).comp (expand f) ∧
        HHBarMap.Strict (relativeCollapseLabel33 d (u,0)) (relativeCollapseLabel33 d (v,0)) f


theorem NativeOrdinaryParityCommonKeller33.toStored33
    (q : NativeOrdinaryParityCommonKeller33 k I B) :
    FixedPeriodParityCommonKellerInput33 k I B where
  common := by
    intro a b d P Q hp hq fa fb ua ub path
    obtain ⟨n₀,n₁,unit,⟨s⟩⟩ := q.common P Q hp hq fa fb ua ub path
    exact ⟨n₀,n₁,unit,s.toFoldedCommon33⟩
  compare := by
    intro A C a b d P Q g h u v m r M N hm hn n₀ n₁ unit s
    exact q.compare P Q M N hm hn n₀ n₁ unit s.toNativeSpan33

theorem FixedPeriodParityCommonKellerInput33.toNative33
    (q : FixedPeriodParityCommonKellerInput33 k I B) :
    NativeOrdinaryParityCommonKeller33 k I B where
  common := by
    intro a b d P Q hp hq fa fb ua ub path
    obtain ⟨n₀,n₁,unit,s⟩ := q.common P Q hp hq fa fb ua ub path
    exact ⟨n₀,n₁,unit,s.toNativeSpan33⟩
  compare := by
    intro A C a b d P Q g h u v m r M N hm hn n₀ n₁ unit s
    obtain ⟨span⟩ := s
    exact q.compare P Q M N hm hn n₀ n₁ unit span.toFoldedCommon33

theorem nativeOrdinaryParityKeller_iff_stored33 :
    NativeOrdinaryParityCommonKeller33 k I B ↔ FixedPeriodParityCommonKellerInput33 k I B :=
  ⟨NativeOrdinaryParityCommonKeller33.toStored33,FixedPeriodParityCommonKellerInput33.toNative33⟩

#print axioms NativeOrdinaryParityCommonKeller33.toStored33
#print axioms FixedPeriodParityCommonKellerInput33.toNative33
#print axioms nativeOrdinaryParityKeller_iff_stored33
end HigherReconstruction.Characteristic.K.HExt.Unary.Monomial.Graph
