import HigherReconstruction.DiagonalPeriodFunctor
import HigherReconstruction.DiagonalPeriodMatch
import HigherReconstruction.DiagonalBRTVOriginalHZeroIdentityZeroBoundary31
import HigherReconstruction.DiagonalBRTVDrinfeldWordExprActualLiteral31
import HigherReconstruction.DiagonalBRTVTableHomLiftStrictCone31
import HigherReconstruction.HHPeriodRealized

/-! A fixed strict Booth action descends, already on chains, from the
explicit tensor-word Drinfeld quotient of this very source by its
intrinsic objects to the actual full subcategory thick(f Q).
The positive result is not a universal assertion about arbitrary roofs
or about the W chosen in an unrelated DG.Model. Source dg labels and
the object map f are unchanged; ULift changes only Hom universe. -/
noncomputable section
namespace HigherReconstruction.Periodic.Cat.DG
open HigherReconstruction.PointRecovery.Morita
open TableHomLift31 (liftTable componentEquiv strictConeHomLift31 liftTable_contraction_iff)
open Table.DrinfeldWordExpr31 (constructedLiteralDrinfeld31)
universe u v w
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 1300000

/-- No quasi-fully-faithfulness is demanded for the strict map.
The raw-left-then-right periodic convention is reversed in table.m. -/
def actualStrictConeFunctorFromOldDGArrow85
    {k : Type u} [Field k] {O : Type v} {U : Type w}
    {C : HigherReconstruction.Periodic.Cat.{u} O} {D : HigherReconstruction.Periodic.Cat.{u} U}
    [Enriched k C] [Enriched k D] {A : DG k C} {L : DG k D}
    {f : O → U} {F : Functor C D f} (s : Strict A L F) :
    Table.StrictConeFunctor31 A.chain.table L.chain.table f where
  map := s.actual.restricted
  unit X := Subtype.ext (s.actual.raw.one X)
  comp _ x y := Subtype.ext (s.actual.raw.mul y.val x.val)

variable {k : Type u} [Field k] {O U : Type (u+1)}
  {C : HigherReconstruction.Periodic.Cat.{u} O} {D : HigherReconstruction.Periodic.Cat.{u} U}
  [Enriched k C] [Enriched k D] {A : DG k C} {L : DG k D}
  {f : O → U} {F : Functor C D f}

/-- Data on the literal word quotient, including the image of every
original arrow in every degree and of each new epsilon. -/
def ActualFixedPhysicalDrinfeldRestriction85 (s : Strict A L F) : Prop :=
  let q := constructedLiteralDrinfeld31 (liftTable A.chain.table) C.Intrinsic
  let R := liftTable L.chain.table
  ∃ eps : ∀ X, C.Intrinsic X → (R.hom (f X) (f X)).X (-1),
    (∀ X h, (R.hom (f X) (f X)).d (-1) (eps X h) = R.id (f X)) ∧
    Nonempty (Table.ExactDrinfeldStrictExtension31 q.ingress
      (strictConeHomLift31 (actualStrictConeFunctorFromOldDGArrow85 s)) q.epsilon eps)

/-- Kill only the actual intrinsic objects of the fixed supplied map;
its actual original chains, source/target labels, and q are retained. -/
theorem actualFixedKillingArrowHasLiteralDrinfeldRestriction85 (s : Strict A L F)
    (kill : ∀ X, C.Intrinsic X → D.IsZero (f X)) : ActualFixedPhysicalDrinfeldRestriction85 s := by
  let q := constructedLiteralDrinfeld31 (liftTable A.chain.table) C.Intrinsic
  let R := liftTable L.chain.table
  let G := strictConeHomLift31 (actualStrictConeFunctorFromOldDGArrow85 s)
  have raw (X : O) (h : C.Intrinsic X) :
      ∃ v : (L.chain.table.hom (f X) (f X)).X (-1),
        (L.chain.table.hom (f X) (f X)).d (-1) v = L.chain.table.id (f X) := by
    apply Table.originalHZero_literal_identZero_boundary31
    apply (L.zeroClass (f X) (f X)).injective
    rw [map_zero]
    apply Subtype.ext
    exact (L.unitClass (f X)).trans (kill X h)
  let eps (X : O) (h : C.Intrinsic X) : (R.hom (f X) (f X)).X (-1) :=
    componentEquiv (L.chain.table.hom (f X) (f X)) (-1) (Classical.choose (raw X h))
  have deps (X : O) (h : C.Intrinsic X) :
      (R.hom (f X) (f X)).d (-1) (eps X h) = R.id (f X) :=
    (liftTable_contraction_iff L.chain.table (f X) (Classical.choose (raw X h))).mpr
      (Classical.choose_spec (raw X h))
  exact ⟨eps,deps,⟨q.extend R f G eps deps⟩⟩

/-- In the actual Booth case not even kill/restriction is a premise:
the real kernel is proved from the comparison on Q and the hypersurface
period, and toThick retains the very same raw maps. -/
theorem actualOriginalBoothIntoThickOnLiteralDrinfeld85 {Q : O} (x : Action A L F Q) :
    ActualFixedPhysicalDrinfeldRestriction85 (x.arrow.toThick x.generator) :=
  actualFixedKillingArrowHasLiteralDrinfeldRestriction85 (x.arrow.toThick x.generator)
    (fun X h => ((x.arrow.recovers x.generator x.booth x.period).intrinsic_kernel X).mp h)

#print axioms actualStrictConeFunctorFromOldDGArrow85
#print axioms actualFixedKillingArrowHasLiteralDrinfeldRestriction85
#print axioms actualOriginalBoothIntoThickOnLiteralDrinfeld85
end HigherReconstruction.Periodic.Cat.DG
end