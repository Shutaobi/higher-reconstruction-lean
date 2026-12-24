import HigherReconstruction.PaperJoins.Sec033ActualFoldedNativeCohomFiniteNonzeroUnit
import HigherReconstruction.PaperJoins.Sec033ActualFixedPeriodParityKellerNamedFieldPort
import HigherReconstruction.PaperJoins.Sec033ActualRelativeLiftBarChainAndStrictUnit

/-! Named ordinary field-linear parity minimal-model theorem in two
exactly specified uses for the marked common coefficient packet.

Keller math/9910179v2 Thm. 3.7, proof 8.2 and 8.1 gives a common
minimal model for the actual field-linear parity DG zigzag and
comparison between selected minimal models through that common
source. Strict unitality uses Lefèvre-Hasegawa math/0310337 Thm.
3.2.2.1 as in Smith 1910.01096 Rem. 1.11 (respecting parity).
The finite basis is justified by the actual finite H0/H1 coordinate
spaces (the native unary inverse matrix theorem). The wordwise
coordinate form of the maps is precisely the native folded-row
semantics already proved. Neither period-linearity in every higher
slot, right equivalence, nor existence of a strict DG marked
zigzag after field transport is included in the named input. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Unary.Monomial.Graph
open HigherReconstruction.Characteristic.K
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.DiagonalDGA HigherReconstruction.DiagonalClasses
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.BarVariation HigherReconstruction.BarMarked
open HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open KoszulModel
open HigherReconstruction.ContactDescent.Small (FoldedCommon33)
open scoped Classical
universe u v
variable {k : Type u} [Field k] [CharZero k] {I B : Type v}
  [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
variable {A C : Type (max u v)}
set_option maxHeartbeats 1500000
set_option maxRecDepth 3500

def FiniteParityBasis33 (n₀ n₁ : ℕ) : Bool → Type
  | false => Fin n₀
  | true => Fin n₁

instance (n₀ n₁ : ℕ) (a : Bool) : Fintype (FiniteParityBasis33 n₀ n₁ a) := by
  cases a with
  | false => exact (inferInstance : Fintype (Fin n₀))
  | true => exact (inferInstance : Fintype (Fin n₁))

/-- Both statements concern the SAME two actual folded native dg
point algebras, not an unrelated common target or a period-ring
minimal model. The second uses an actual common strict parity
minimal source and its quasi maps, which survive scalar transport. -/
structure FixedPeriodParityCommonKellerInput33 (k : Type u) [Field k] [CharZero k]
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
      FoldedCommon33 (FiniteParityBasis33 n₀ n₁) unit d a b
  compare : ∀ {A C : Type (max u v)} {a : I→MvPowerSeries I k} {b : B→MvPowerSeries B k}
    {d : Bool} (P : ActualPeriodicDG33 (model a d)) (Q : ActualPeriodicDG33 (model b d))
    {g : A→ℤ} {h : C→ℤ} {u : A} {v : C}
    {m : List (A×ℤ)→Letters k (A×ℤ)} {r : List (C×ℤ)→Letters k (C×ℤ)}
    (M : Minimal a d (wt d g) m) (N : Minimal b d (wt d h) r),
    ActualRelativeFoldedLocalData33 a d P g u m M →
    ActualRelativeFoldedLocalData33 b d Q h v r N →
    ∀ (n₀ n₁ : ℕ) (unit : Sigma (FiniteParityBasis33 n₀ n₁)),
      FoldedCommon33 (FiniteParityBasis33 n₀ n₁) unit d a b →
      ∃ f : List (RelativeBaseLabel33 d A)→Letters k (RelativeBaseLabel33 d C),
        f []=0 ∧ Parity (relativeBaseGrade33 d g) (relativeBaseGrade33 d h) 0 f ∧
        Function.Bijective (unary f) ∧
        (expand f).comp (insertionBar (relativeBaseGrade33 d g) (relativeFoldArray33 d m))=
          (insertionBar (relativeBaseGrade33 d h) (relativeFoldArray33 d r)).comp (expand f) ∧
        HHBarMap.Strict (relativeCollapseLabel33 d (u,0)) (relativeCollapseLabel33 d (v,0)) f

end HigherReconstruction.Characteristic.K.HExt.Unary.Monomial.Graph

namespace HigherReconstruction.Characteristic.K.HExt.Unary.Monomial.Graph.SourceData
open HigherReconstruction.Characteristic.K
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.DiagonalDGA
open HigherReconstruction.DiagonalClasses (H cls)
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.BarVariation HigherReconstruction.BarMarked
open HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open HigherReconstruction.ContactDescent.Small (FoldedCommon33)
open Tail
open scoped Classical
universe u v
variable {k : Type u} {I B : Type v} [Field k] [CharZero k]
  [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
variable {a : I→MvPowerSeries I k} {b : B→MvPowerSeries B k}
variable (X : SourceData k I) (Y : SourceData k B)
set_option maxHeartbeats 1800000
set_option maxRecDepth 3800

/-- The actual marked input gives the common finite parity minimal
model by the precisely named literature step, after internal
folding of its SAME original path and exact local models. -/
theorem actualFoldedCommonOfMarkedPath33 (dx : Deep a) (dy : Deep b) (d : Bool)
    (P : ActualPeriodicDG33 (model a d)) (Q : ActualPeriodicDG33 (model b d))
    (hp : KoszulModel.NativeActualPeriodCompatible33 a d P)
    (hq : KoszulModel.NativeActualPeriodCompatible33 b d Q)
    (z : ActualPeriodMarkedZigzag33
      (⟨model a d,P⟩ : ActualPeriodMarkedObject33 k)
      (⟨model b d,Q⟩ : ActualPeriodMarkedObject33 k))
    (ku : FixedPeriodParityCommonKellerInput33 k I B) :
    ∃ (n₀ n₁ : ℕ) (unit : Sigma (FiniteParityBasis33 n₀ n₁)),
      FoldedCommon33 (FiniteParityBasis33 n₀ n₁) unit d a b := by
  obtain ⟨path⟩ := actualFoldedChosenPath33 z
  exact ku.common P Q hp hq
    (HigherReconstruction.ContactDescent.Small.actualFoldedCohomFinite33 a d dx)
    (HigherReconstruction.ContactDescent.Small.actualFoldedCohomFinite33 b d dy)
    (HigherReconstruction.ContactDescent.Small.actualFoldedUnitClassNonzero33 a d dx)
    (HigherReconstruction.ContactDescent.Small.actualFoldedUnitClassNonzero33 b d dy) path

/-- After field transport no strict DG zigzag in the new field
is posited. Ordinary field comparison through the actual common
strict parity minimal model supplies f; the original all-shift
return and unit are checked internally exactly as before. -/
theorem actualRelativeStrictOriginalRouteOfFoldedCommon33 (sx : X.Square) (sy : Y.Square)
    (hx : DiagonalMixed.Splits X.h a) (hy : DiagonalMixed.Splits Y.h b) (dx : Deep a) (dy : Deep b)
    (x : X.TailIdentity) (y : Y.TailIdentity) (d : Bool)
    (P : ActualPeriodicDG33 (model a d)) (Q : ActualPeriodicDG33 (model b d))
    (hp : KoszulModel.NativeActualPeriodCompatible33 a d P)
    (hq : KoszulModel.NativeActualPeriodCompatible33 b d Q)
    (n₀ n₁ : ℕ) (unit : Sigma (FiniteParityBasis33 n₀ n₁))
    (z : FoldedCommon33 (FiniteParityBasis33 n₀ n₁) unit d a b)
    (ku : FixedPeriodParityCommonKellerInput33 k I B) :
    ∃ E : X.UnitalComparison Y d,RelativePeriodArray33 (factor d) E.arrow.terms := by
  obtain ⟨M,hu,fb,mb⟩ := X.actualStrictRelativeModel33 sx hx dx x d
  obtain ⟨N,hv,gb,rb⟩ := Y.actualStrictRelativeModel33 sy hy dy y d
  have mg (w : List (X.T.S×ℤ)) (i : X.T.S×ℤ) (hi : i∈(X.unfolded d w).support) :
      wt d X.T.g i=degree (wt d X.T.g) w+1 :=
    (X.N.grade.support d w i hi).1
  have rg (w : List (Y.T.S×ℤ)) (i : Y.T.S×ℤ) (hi : i∈(Y.unfolded d w).support) :
      wt d Y.T.g i=degree (wt d Y.T.g) w+1 :=
    (Y.N.grade.support d w i hi).1
  have MP := actualRelativeFoldedLocalDataOfOriginal33 P hp M hu mb mg fb
  have NQ := actualRelativeFoldedLocalDataOfOriginal33 Q hq N hv rb rg gb
  obtain ⟨f,h0,hg,hb',hc,hs⟩ := ku.compare P Q M N MP NQ n₀ n₁ unit z
  let F := relativeLiftParity33 d X.T.g Y.T.g 0 f
  have fg : Graded (X.weights d) (Y.weights d) F := by
    intro w _ i hi
    simpa only [add_zero] using relativeLiftParity_grade33 d X.T.g Y.T.g 0 f hg w i hi
  have fi : Function.Bijective (unary F) :=
    relativeLiftParity_bij33 d X.T.g Y.T.g f hg hb'
  have fc : (expand F).comp (insertionBar (X.weights d) (X.unfolded d)) =
      (insertionBar (Y.weights d) (Y.unfolded d)).comp (expand F) :=
    relativeLiftParity_chain33 d X.T.g Y.T.g (X.unfolded d) (Y.unfolded d)
      mb rb mg rg M.form N.form f hg hc
  have fs : HHBarMap.Strict (X.T.u,0) (Y.T.u,0) F :=
    relativeLiftParity_strict33 d X.T.g Y.T.g X.T.u Y.T.u X.T.unit_grade Y.T.unit_grade f hs
  have f0 : F []=0 := by
    simp [F,relativeLiftParity33,lift,h0]
  let R : Route (X.weights d) (Y.weights d) (X.unfolded d) (Y.unfolded d) :=
    Route.ofArray F fg fi fc
  have he : R.terms=F := by
    funext w
    change corestrict (expand F (word w))=F w
    rw [←LinearMap.comp_apply,corestrict_expand,taylor_word]
    cases w
    · exact f0.symm
    · rfl
  have s : HHBarMap.Strict (X.T.u,0) (Y.T.u,0) R.terms := by rw [he];exact fs
  refine ⟨⟨R,s⟩,?_⟩
  change RelativePeriodArray33 (factor d) R.terms
  rw [he]
  exact relativeLiftParity_balance33 d X.T.g Y.T.g 0 f

#print axioms actualFoldedCommonOfMarkedPath33
#print axioms actualRelativeStrictOriginalRouteOfFoldedCommon33
end HigherReconstruction.Characteristic.K.HExt.Unary.Monomial.Graph.SourceData
