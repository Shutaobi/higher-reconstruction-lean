import HigherReconstruction.PaperJoins.Sec085LiteralQChartFromActualSourceConventionDrinfeldVerdierFractions
import HigherReconstruction.PaperJoins.Sec085FixedWordOldQHZeroIngressOnOriginalPhysicalClasses
import HigherReconstruction.DiagonalBRTVStrictConeFunctorShiftQuasi31
import HigherReconstruction.DiagonalBRTVStrictConeFunctorPreservesShifts31

/-! Genuine comparison of the chosen old q with the literal Drinfeld
word model, after the unavoidable Hom-universe lift. The actual
specified epsilon extension commutes with the same source arrows.
Authentic degree-zero roofs prove bijectivity on H⁰, and actual
source shifts upgrade it to every degree. No arbitrary old W cone
convention, small-carrier definitional equality, or comparison
quasi-equivalence is postulated. -/
noncomputable section
namespace HigherReconstruction.Periodic.Cat.DG
open CategoryTheory HigherReconstruction.PointRecovery.Morita
open DiagonalClasses (onH)
open TableHomLift31
open Table.DrinfeldWordExpr31 (constructedLiteralDrinfeld31)
universe u
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2600000
variable {k : Type u} [Field k] {O : Type (u+1)}
variable {C V : HigherReconstruction.Periodic.Cat.{u} O}
variable [Enriched k C] [Enriched k V]
variable {A : DG k C} {W : DG k V} {q : Functor C V id}
local notation "S" => liftTable A.chain.table
local notation "Q" => constructedLiteralDrinfeld31 S C.Intrinsic
local notation "L" => liftTable W.chain.table
local notation "R" => Table.drinfeld34RepresentedConeFamily31 S C.Intrinsic

theorem actualIntrinsicWordQShifts85
    (pre : A.chain.table.Pretriangulated) : (Q).dg.Shifts := by
  intro X n
  obtain ⟨Y,a,b,ha,hb⟩ := (liftTable_pretriangulated31 pre).1 X n
  have hs : (S).Shift Y X n := ⟨a,b,ha,hb⟩
  obtain ⟨a',b',ha',hb'⟩ := (Q).ingress.imageShift31 hs
  exact ⟨Y,a',b',ha',hb'⟩

theorem actualFixedWordToChosenOldQHasAllCohomology85
    (v : Quotient A W q C.Intrinsic)
    (common : CommonRefinement q C.Intrinsic)
    (cc : A.ConeConvention) (pre : A.chain.table.Pretriangulated)
    (dr : Table.Drinfeld34PublishedLiteralPretriangulated31 k)
    (cf : (R).HasRightCalculusOfFractions)
    {eps : ∀ X, C.Intrinsic X → ((L).hom X X).X (-1)}
    (e : Table.ExactDrinfeldStrictExtension31 (Q).ingress
      (strictConeHomLift31 (actualStrictConeFunctorFromOldDGArrow85 v.arrow)) (Q).epsilon eps) :
    ∀ (X Y : O) (n : ℤ), Function.Bijective (onH (e.extension.map X Y) n) := by
  let p := literalDrinfeldHZeroRoofChart85 A cc pre dr cf
  let r := oldLiftHZeroQuotientChart85 (W:=W) v.roofs
  let J := strictConeFunctorHZero31 e.extension
  have comm : ∀ {X Y : O} (a : C.W X Y 0), J.map (p.read a) = r.read a := by
    intro X Y a
    exact actualFixedWordOldQHZeroIngressSquare85 v e X Y a
  have refineR : r.CommonRefinement85 :=
    oldLiftHZeroQuotientChart_common85 (W:=W) v.roofs common
  have h0 (X Y : O) : Function.Bijective (onH (e.extension.map X Y) 0) :=
    p.exactIngressMap_bijective85 J r comm refineR X Y
  intro X Y
  exact e.extension.onHBij_of_shifts31 (actualIntrinsicWordQShifts85 (A:=A) pre) h0 X Y

theorem actualChosenOldQHasLiteralDrinfeldComparison85
    (v : Quotient A W q C.Intrinsic)
    (common : CommonRefinement q C.Intrinsic)
    (cc : A.ConeConvention) (pre : A.chain.table.Pretriangulated)
    (dr : Table.Drinfeld34PublishedLiteralPretriangulated31 k)
    (cf : (R).HasRightCalculusOfFractions) :
    ∃ eps : ∀ X, C.Intrinsic X → ((L).hom X X).X (-1),
      (∀ X h, ((L).hom X X).d (-1) (eps X h) = (L).id X) ∧
      ∃ e : Table.ExactDrinfeldStrictExtension31 (Q).ingress
        (strictConeHomLift31 (actualStrictConeFunctorFromOldDGArrow85 v.arrow)) (Q).epsilon eps,
        FixedWordOldQHZeroIngressSquare85 v e ∧
        ∀ (X Y : O) (n : ℤ), Function.Bijective (onH (e.extension.map X Y) n) := by
  obtain ⟨eps,deps,e,he⟩ := actualChosenOldQHasFixedWordHZeroIngressSquare85 v
  exact ⟨eps,deps,e,he,actualFixedWordToChosenOldQHasAllCohomology85 v common cc pre dr cf e⟩

#print axioms actualIntrinsicWordQShifts85
#print axioms actualFixedWordToChosenOldQHasAllCohomology85
#print axioms actualChosenOldQHasLiteralDrinfeldComparison85
end HigherReconstruction.Periodic.Cat.DG
end
