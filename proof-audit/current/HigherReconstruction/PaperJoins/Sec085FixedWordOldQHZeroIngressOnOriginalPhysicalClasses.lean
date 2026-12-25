import HigherReconstruction.PaperJoins.Sec085ChosenOldQReceivesLiteralWordWithAllGradedIngress
import HigherReconstruction.PaperJoins.Sec085ActualOldQDegreeZeroChartFromRealQuotientAndLiftedClass
import HigherReconstruction.DiagonalBRTVDrinfeld34PublishedLiteralPretriangulated31
import HigherReconstruction.DiagonalBRTVTableHomLiftStrictHZero31

/-! The genuine degree-zero comparison of the two quotient charts, evaluated
at *their own* source arrow and original change-of-universe equivalences.
The strict word extension realizes this square, for any choice of contracting
generators realizing the same original q. No fullness or localization property
of either output functor is used to obtain this input square. -/
noncomputable section
namespace HigherReconstruction.Periodic.Cat.DG
open HigherReconstruction.PointRecovery.Morita
open DiagonalClasses (onH)
open TableHomLift31 (liftTable liftHGradeEquiv31 strictConeHomLift31 strictConeFunctorHZero31)
open Table.DrinfeldWordExpr31 (constructedLiteralDrinfeld31)
universe u
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 1000000
variable {k : Type u} [Field k] {O : Type (u+1)}
variable {C V : HigherReconstruction.Periodic.Cat.{u} O} [Enriched k C] [Enriched k V]
variable {A : DG k C} {W : DG k V} {q : Functor C V id}

/-- Exact H⁰ input required by the roof presentation on the original
objects X,Y. The type of a is old C.W, not the Hom of an abstract copy. -/
def FixedWordOldQHZeroIngressSquare85
    (v : Quotient A W q C.Intrinsic)
    {eps : ∀ X, C.Intrinsic X → ((liftTable W.chain.table).hom X X).X (-1)}
    (e : Table.ExactDrinfeldStrictExtension31
      (constructedLiteralDrinfeld31 (liftTable A.chain.table) C.Intrinsic).ingress
      (strictConeHomLift31 (actualStrictConeFunctorFromOldDGArrow85 v.arrow))
      (constructedLiteralDrinfeld31 (liftTable A.chain.table) C.Intrinsic).epsilon eps) : Prop :=
  ∀ (X Y : O) (a : C.W X Y 0),
    (strictConeFunctorHZero31 e.extension).map (X:=⟨X⟩) (Y:=⟨Y⟩)
      ((Table.drinfeld34LiteralHZeroIngress31
        (constructedLiteralDrinfeld31 (liftTable A.chain.table) C.Intrinsic)).map
        (X:=⟨X⟩) (Y:=⟨Y⟩)
        ((oldLiftHZeroClass85 A X Y).symm (⟨a.val,a.property⟩ : C.space k X Y 0))) =
      oldLiftHZeroQuotientRead85 (W:=W) (q:=q) a

theorem actualFixedWordOldQHZeroIngressSquare85
    (v : Quotient A W q C.Intrinsic)
    {eps : ∀ X, C.Intrinsic X → ((liftTable W.chain.table).hom X X).X (-1)}
    (e : Table.ExactDrinfeldStrictExtension31
      (constructedLiteralDrinfeld31 (liftTable A.chain.table) C.Intrinsic).ingress
      (strictConeHomLift31 (actualStrictConeFunctorFromOldDGArrow85 v.arrow))
      (constructedLiteralDrinfeld31 (liftTable A.chain.table) C.Intrinsic).epsilon eps) :
    FixedWordOldQHZeroIngressSquare85 v e := by
  intro X Y a
  let Q := constructedLiteralDrinfeld31 (liftTable A.chain.table) C.Intrinsic
  let z := (A.zeroClass X Y).symm (⟨a.val,a.property⟩ : C.space k X Y 0)
  have hz : A.cohom X Y 0 (A.chain.changeH X Y 0 z) =
      (⟨a.val,a.property⟩ : C.space k X Y 0) :=
    (A.zeroClass X Y).apply_symm_apply _
  let g := actualStrictConeFunctorFromOldDGArrow85 v.arrow
  let ut := liftHGradeEquiv31 (A.chain.table.hom X Y) 0
  let uw := liftHGradeEquiv31 (W.chain.table.hom X Y) 0
  have b := (actualDrinfeldStrictExtensionOnBaseCohomology85 e X Y 0 (ut z)).trans
    (actualStrictHomUpCommutesOnEveryGrade85 g X Y 0 z)
  have d := (congrArg (fun w => uw.symm w) b).trans (uw.symm_apply_apply _)
  apply (oldLiftHZeroClass85 W X Y).injective
  calc
    _ = W.cohom X Y 0 (W.chain.changeH X Y 0 (uw.symm
        (onH (e.extension.map X Y) 0 (onH (Q.ingress.map X Y) 0 (ut z))))) := rfl
    _ = W.cohom X Y 0 (W.chain.changeH X Y 0 (onH (g.map X Y) 0 z)) :=
      congrArg (fun t => W.cohom X Y 0 (W.chain.changeH X Y 0 t)) d
    _ = (⟨q.map a.val,q.grade a.property⟩ : V.space k X Y 0) :=
      Subtype.ext ((congrArg (fun t => (W.cohom X Y 0 t).val)
        (v.arrow.actual.change_natural X Y 0 z)).trans
        (((v.arrow.square X Y 0 (A.chain.changeH X Y 0 z)).symm).trans
          (congrArg (fun t : C.space k X Y 0 => q.map t.val) hz)))
    _ = _ := ((oldLiftHZeroClass85 W X Y).apply_symm_apply _).symm

/-- In particular a concrete strict comparison satisfying the chart
square exists on every source arrow, obtained from the actual killing
homotopy of the selected q and acting on the same old target W. -/
theorem actualChosenOldQHasFixedWordHZeroIngressSquare85
    (v : Quotient A W q C.Intrinsic) :
    let Q := constructedLiteralDrinfeld31 (liftTable A.chain.table) C.Intrinsic
    let L := liftTable W.chain.table
    ∃ eps : ∀ X, C.Intrinsic X → (L.hom X X).X (-1),
      (∀ X h, (L.hom X X).d (-1) (eps X h) = L.id X) ∧
      ∃ e : Table.ExactDrinfeldStrictExtension31 Q.ingress
        (strictConeHomLift31 (actualStrictConeFunctorFromOldDGArrow85 v.arrow)) Q.epsilon eps,
        FixedWordOldQHZeroIngressSquare85 v e := by
  obtain ⟨eps,deps,⟨e⟩⟩ := actualFixedKillingArrowHasLiteralDrinfeldRestriction85 v.arrow v.kill
  exact ⟨eps,deps,e,actualFixedWordOldQHZeroIngressSquare85 v e⟩

#print axioms actualFixedWordOldQHZeroIngressSquare85
#print axioms actualChosenOldQHasFixedWordHZeroIngressSquare85
end HigherReconstruction.Periodic.Cat.DG
end
