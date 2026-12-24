import HigherReconstruction.PaperJoins.Sec033ActualFixedPeriodParityKellerNamedFieldPort
import HigherReconstruction.PaperJoins.Sec033ActualRelativeLiftBarChainAndStrictUnit

/-! Internal return from the parity comparison of the actual selected
local Smith models. We obtain *every* original Laurent/Clifford Taylor
slot, retaining the two q residues when d=true. The chosen unit and
fixed even period are derived on the resulting strict original route.
In particular we do not assume the original comparison U-linear at
higher arities merely because it preserves its unary period class. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Unary.Monomial.Graph.SourceData
open HigherReconstruction.Characteristic.K
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.DiagonalDGA
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.BarVariation HigherReconstruction.BarMarked
open HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open Tail
open scoped Classical
universe u v
variable {k : Type u} {I J : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J]
variable {a : I→MvPowerSeries I k} {b : J→MvPowerSeries J k}
variable (X : SourceData k I) (Y : SourceData k J)
set_option maxHeartbeats 1800000
set_option maxRecDepth 3800

theorem actualRelativeStrictOriginalRoute33 (sx : X.Square) (sy : Y.Square)
    (hx : DiagonalMixed.Splits X.h a) (hy : DiagonalMixed.Splits Y.h b) (dx : Deep a) (dy : Deep b)
    (x : X.TailIdentity) (y : Y.TailIdentity) (d : Bool)
    (P : ActualPeriodicDG33 (model a d)) (Q : ActualPeriodicDG33 (model b d))
    (hp : KoszulModel.NativeActualPeriodCompatible33 a d P)
    (hq : KoszulModel.NativeActualPeriodCompatible33 b d Q)
    (z : ActualPeriodMarkedZigzag33
      (⟨model a d,P⟩ : ActualPeriodMarkedObject33 k)
      (⟨model b d,Q⟩ : ActualPeriodMarkedObject33 k))
    (ku : FixedPeriodParityKellerInput33 k I J) :
    ∃ E : X.UnitalComparison Y d,
      RelativePeriodArray33 (factor d) E.arrow.terms := by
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
  obtain ⟨path⟩ := actualFoldedChosenPath33 z
  obtain ⟨f,hf⟩ := ku P Q M N MP NQ path
  let F := relativeLiftParity33 d X.T.g Y.T.g 0 f
  have fg : Graded (X.weights d) (Y.weights d) F := by
    intro w _ i hi
    simpa only [add_zero] using relativeLiftParity_grade33 d X.T.g Y.T.g 0 f hf.grade w i hi
  have fi : Function.Bijective (unary F) :=
    relativeLiftParity_bij33 d X.T.g Y.T.g f hf.grade hf.bij
  have fc : (expand F).comp (insertionBar (X.weights d) (X.unfolded d)) =
      (insertionBar (Y.weights d) (Y.unfolded d)).comp (expand F) :=
    relativeLiftParity_chain33 d X.T.g Y.T.g (X.unfolded d) (Y.unfolded d)
      mb rb mg rg M.form N.form f hf.grade hf.chain
  have fs : HHBarMap.Strict (X.T.u,0) (Y.T.u,0) F :=
    relativeLiftParity_strict33 d X.T.g Y.T.g X.T.u Y.T.u X.T.unit_grade Y.T.unit_grade f hf.strict
  have f0 : F []=0 := by
    simp [F,relativeLiftParity33,lift,hf.empty]
  let R : Route (X.weights d) (Y.weights d) (X.unfolded d) (Y.unfolded d) :=
    Route.ofArray F fg fi fc
  have he : R.terms=F := by
    funext w
    change corestrict (expand F (word w))=F w
    rw [←LinearMap.comp_apply,corestrict_expand,taylor_word]
    cases w
    · exact f0.symm
    · rfl
  have s : HHBarMap.Strict (X.T.u,0) (Y.T.u,0) R.terms := by rw [he]; exact fs
  refine ⟨⟨R,s⟩,?_⟩
  change RelativePeriodArray33 (factor d) R.terms
  rw [he]
  exact relativeLiftParity_balance33 d X.T.g Y.T.g 0 f

#print axioms actualRelativeStrictOriginalRoute33
end HigherReconstruction.Characteristic.K.HExt.Unary.Monomial.Graph.SourceData
