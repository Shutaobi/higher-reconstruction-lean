import HigherReconstruction.PaperJoins.Sec033ActualRelativeStrictOriginalRouteFromFoldedKeller
import HigherReconstruction.PaperJoins.Sec033ActualCommonPacketFromOwnModels
import HigherReconstruction.PaperJoins.Sec033ActualOriginalPaletteFiniteFromOwnH

/-! Actual original marked dg zigzag over k, followed by one marked
countable coefficient descent, on the SAME local models chosen for the
folded Keller comparison. The two actual arrows and their strict units
remain visible as equalities on the original packet. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Unary.Monomial.Graph.SourceData
open HigherReconstruction.Characteristic.K
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.DiagonalDGA
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.BarVariation HigherReconstruction.BarMarked
open HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open HigherReconstruction.ContactDescent.Small HigherReconstruction.ContactDescent.Small.Bridge
open Tail
open scoped Classical
variable {k K I J : Type} [Field k] [Field K] [CharZero k] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J]
variable {a : I→MvPowerSeries I k} {b : J→MvPowerSeries J k}
variable (X : SourceData k I) (Y : SourceData k J)
set_option maxHeartbeats 1800000
set_option maxRecDepth 4300

theorem actualMarkedCommonCountableFromOriginalZigzag33 (sx : X.Square) (sy : Y.Square)
    (hx : DiagonalMixed.Splits X.h a) (hy : DiagonalMixed.Splits Y.h b)
    (dx : Deep a) (dy : Deep b) (x : X.TailIdentity) (y : Y.TailIdentity) (d : Bool)
    (P : ActualPeriodicDG33 (model a d)) (Q : ActualPeriodicDG33 (model b d))
    (hp : KoszulModel.NativeActualPeriodCompatible33 a d P)
    (hq : KoszulModel.NativeActualPeriodCompatible33 b d Q)
    (z : ActualPeriodMarkedZigzag33
      (⟨model a d,P⟩ : ActualPeriodMarkedObject33 k)
      (⟨model b d,Q⟩ : ActualPeriodMarkedObject33 k))
    (ku : FixedPeriodParityKellerInput33 k I J) (ext : Universal k K) :
    ∃ M : KoszulModel.Minimal a d (X.weights d) (X.unfolded d),
      letI : Finite X.T.S := actualModelBaseLabelsFinite33 M dx.clean
      ∃ (N : KoszulModel.Minimal b d (Y.weights d) (Y.unfolded d))
        (R : Route (X.weights d) (Y.weights d) (X.unfolded d) (Y.unfolded d)),
      let e := actualDegreeLabelEquiv33 d X.T.g
      let sigma := actualDegreeLabelShift33 d X.T.g
      let u := e.symm (X.T.u,0)
      ∃ (D : Packet k I J d (ActualDegreeLabel33 d X.T.g)) (L : Subfield k),
        Countable L ∧
        ∃ (D₀ : Packet L I J d (ActualDegreeLabel33 d X.T.g)) (ι : L→+*K),
          D.m=opsRelabel33 e (X.unfolded d) ∧
          D.left.f=X.h ∧ D.left.b=a ∧ D.right.f=Y.h ∧ D.right.b=b ∧
          D.left.out=Reverse.readings (arrowRelabel33 M.arrow e) ∧
          D.right.out=Reverse.readings (arrowRelabel33 (N.arrow.compose R) e) ∧
          D₀.change L.subtype=D ∧ D.Valid ∧ D.StrictPeriodMarked33 sigma u ∧
          D₀.Valid ∧ D₀.StrictPeriodMarked33 sigma u ∧
          (D₀.change ι).Valid ∧ (D₀.change ι).StrictPeriodMarked33 sigma u := by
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
  have f0 : F []=0 := by simp [F,relativeLiftParity33,lift,hf.empty]
  let R : Route (X.weights d) (Y.weights d) (X.unfolded d) (Y.unfolded d) :=
    Route.ofArray F fg fi fc
  have he : R.terms=F := by
    funext w
    change corestrict (expand F (word w))=F w
    rw [←LinearMap.comp_apply,corestrict_expand,taylor_word]
    cases w
    · exact f0.symm
    · rfl
  have st : HHBarMap.Strict (X.T.u,0) (Y.T.u,0) R.terms := by rw [he]; exact fs
  have eb : RelativePeriodArray33 (factor d) R.terms := by
    rw [he]; exact relativeLiftParity_balance33 d X.T.g Y.T.g 0 f
  have m0 : X.unfolded d []=0 := by
    have h0 : X.m []=0 := vanish _ (w:=[]) (by simp)
    change lift d X.T.g X.T.g 1 X.m []=0
    simp [lift,h0]
  letI : Finite X.T.S := actualModelBaseLabelsFinite33 M dx.clean
  obtain ⟨D,hm,hf₁,ha,hf₂,hb,hl,hr,hD,hmark⟩ :=
    actualStrictCommonPacketFromOwnModels33 M N (X.T.u,0) (Y.T.u,0)
      hu hv m0 mg mb fb gb R eb st X.h Y.h hx hy dx dy
  obtain ⟨L,hL,D₀,ι,hD₀,hv₀,hvK,hm₀,hmK⟩ :=
    D.transport_strictPeriodMarked33 hD _ _ hmark ext
  exact ⟨M,N,R,D,L,hL,D₀,ι,hm,hf₁,ha,hf₂,hb,hl,hr,hD₀,hD,hmark,hv₀,hm₀,hvK,hmK⟩

#print axioms actualMarkedCommonCountableFromOriginalZigzag33
end HigherReconstruction.Characteristic.K.HExt.Unary.Monomial.Graph.SourceData
