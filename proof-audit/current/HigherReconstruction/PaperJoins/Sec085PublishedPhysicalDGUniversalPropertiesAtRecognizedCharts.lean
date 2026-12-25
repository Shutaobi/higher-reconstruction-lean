import HigherReconstruction.PaperJoins.Sec085ChosenOldQActualLiteralDrinfeldComparisonAllGrades
import HigherReconstruction.PaperJoins.Sec085ActualIotaMoritaCriterionOnSameRawTables
import HigherReconstruction.PaperJoins.Sec085ExactDescendsFromOrdinaryVerdierAndDrinfeldRoof
import HigherReconstruction.PaperJoins.Sec085Keller410GenuineRelativeRegularModelLift
import HigherReconstruction.PaperJoins.Sec085GenuineOldPeriodicDGCoordinateRead

/-! Precise named external universal properties on *genuine physical
dg coordinates*. The input is a generic theorem, uniformly over source
and target, not the individual Booth, reconstruction or regular
column conclusion. The chosen old q is required to be the actual
literal Drinfeld quotient up to a strict graded quasi-equivalence,
and the actual old iota is required to be a Morita arrow by the
physical split criterion. The old H* triangles and total Hom must
be the literal reads of the supplied raw dg coordinates. In the
quasi-functor clauses, the named result is read in represented-roof
form in the stated small model (Drinfeld 1.6.2/16.7.2; Keller 4.8,
4.10 and Toën 4.2). This does NOT assert unrestricted resize of
an arbitrary dg category or automatic comparison of arbitrary old
nonphysical graded presentations. -/
noncomputable section
namespace HigherReconstruction.Periodic.Cat.DG
open HigherReconstruction.PointRecovery.Morita
open HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open HigherReconstruction.PeifferBar.Adjoined (GenuineHZeroKaroubian85)
open DiagonalTower (Quasi)
open DiagonalClasses (onH)
open TableHomLift31
open Table.DrinfeldWordExpr31 (constructedLiteralDrinfeld31)
universe u v w
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1700000
variable {k : Type u} [Field k]

/-- Same original q and all literal quotient arrows, not equality of
the small old Hom and the universe-raised word Hom. -/
def PhysicalLiteralDrinfeldChart85 {O : Type (u+1)}
    {C V : HigherReconstruction.Periodic.Cat.{u} O} [Enriched k C] [Enriched k V]
    {A : DG k C} {W : DG k V} {q : Functor C V id}
    (v : Quotient A W q C.Intrinsic) : Prop :=
  let Q := constructedLiteralDrinfeld31 (liftTable A.chain.table) C.Intrinsic
  let L := liftTable W.chain.table
  ∃ eps : ∀ X, C.Intrinsic X → (L.hom X X).X (-1),
    (∀ X h, (L.hom X X).d (-1) (eps X h) = L.id X) ∧
    ∃ e : Table.ExactDrinfeldStrictExtension31 Q.ingress
      (strictConeHomLift31 (actualStrictConeFunctorFromOldDGArrow85 v.arrow)) Q.epsilon eps,
      FixedWordOldQHZeroIngressSquare85 v e ∧
      ∀ (X Y : O) (n : ℤ), Function.Bijective (onH (e.extension.map X Y) n)

theorem actualQHasPhysicalLiteralChart85 {O : Type (u+1)}
    {C V : HigherReconstruction.Periodic.Cat.{u} O} [Enriched k C] [Enriched k V]
    {A : DG k C} {W : DG k V} {q : Functor C V id}
    (v : Quotient A W q C.Intrinsic)
    (common : CommonRefinement q C.Intrinsic)
    (cc : A.ConeConvention) (pre : A.chain.table.Pretriangulated)
    (dr : Table.Drinfeld34PublishedLiteralPretriangulated31 k)
    (cf : (Table.drinfeld34RepresentedConeFamily31
      (liftTable A.chain.table) C.Intrinsic).HasRightCalculusOfFractions) :
    PhysicalLiteralDrinfeldChart85 v :=
  actualChosenOldQHasLiteralDrinfeldComparison85 v common cc pre dr cf

def PhysicalSplitMoritaCriterion85 {O : Type v} {I : Type w}
    {V : HigherReconstruction.Periodic.Cat.{u} O}
    {K : HigherReconstruction.Periodic.Cat.{u} I}
    [Enriched k V] [Enriched k K] {W : DG k V} {Z : DG k K}
    {j : O → I} {ι : Functor V K j} (r : SplitClosure W Z ι) : Prop :=
  (∀ X Y : O, Quasi ((actualStrictConeFunctorFromOldDGArrow85 r.arrow).map X Y)) ∧
  ∀ T : I, ∃ (X : O) (a : Z.chain.table.Hom T (j X) 0)
    (b : Z.chain.table.Hom (j X) T 0),
      Z.chain.table.comp (zero_add (0:ℤ)) b a = Z.chain.table.ident T

theorem actualIotaHasPhysicalMoritaCriterion85 {O : Type v} {I : Type w}
    {V : HigherReconstruction.Periodic.Cat.{u} O}
    {K : HigherReconstruction.Periodic.Cat.{u} I}
    [Enriched k V] [Enriched k K] {W : DG k V} {Z : DG k K}
    {j : O → I} {ι : Functor V K j} (r : SplitClosure W Z ι) :
    PhysicalSplitMoritaCriterion85 r :=
  ⟨actualSplitClosurePhysicalMapsQuasi85 r,actualSplitClosureEveryTargetPhysicalHZeroRetract85 r⟩

/-- The standard existence statements, in the genuine fixed small
coordinate model. Neither full faithfulness of the *descended*
functor nor the reconstruction conclusions occur in their hypotheses
or outputs. Source/target small represented-roof choices are part of
the named theorem in these coordinates, not inferred by resizing. -/
structure PublishedPhysicalDGUniversal85 (k : Type u) [Field k] : Prop where
  ordinaryVerdier : ∀ {O U : Type (u+1)}
    {C V : HigherReconstruction.Periodic.Cat.{u} O}
    {D : HigherReconstruction.Periodic.Cat.{u} U}
    [Enriched k C] [Enriched k V] [Enriched k D]
    {A : DG k C} {W : DG k V} {q : Functor C V id} {L : DG k D}
    (v : Quotient A W q C.Intrinsic),
    A.chain.table.Pretriangulated → L.chain.table.Pretriangulated →
    GenuineOldPeriodicDGRead85 A → GenuineOldPeriodicDGRead85 W → GenuineOldPeriodicDGRead85 L →
    PhysicalLiteralDrinfeldChart85 v → Descent q C.Intrinsic D
  drinfeld162 : ∀ {O U : Type (u+1)}
    {C V : HigherReconstruction.Periodic.Cat.{u} O}
    {D : HigherReconstruction.Periodic.Cat.{u} U}
    [Enriched k C] [Enriched k V] [Enriched k D]
    {A : DG k C} {W : DG k V} {q : Functor C V id} {L : DG k D}
    (v : Quotient A W q C.Intrinsic),
    A.chain.table.Pretriangulated → L.chain.table.Pretriangulated →
    GenuineOldPeriodicDGRead85 A → GenuineOldPeriodicDGRead85 W → GenuineOldPeriodicDGRead85 L →
    PhysicalLiteralDrinfeldChart85 v → UpToNaturalDrinfeldDescent85 A W q C.Intrinsic L
  keller410 : ∀ {O I U : Type (u+1)}
    {V : HigherReconstruction.Periodic.Cat.{u} O}
    {K : HigherReconstruction.Periodic.Cat.{u} I}
    {D : HigherReconstruction.Periodic.Cat.{u} U}
    [Enriched k V] [Enriched k K] [Enriched k D]
    {W : DG k V} {Z : DG k K} {j : O → I} {ι : Functor V K j} {L : DG k D}
    (r : SplitClosure W Z ι),
    GenuineOldPeriodicDGRead85 W → GenuineOldPeriodicDGRead85 Z → GenuineOldPeriodicDGRead85 L →
    PhysicalSplitMoritaCriterion85 r →
    L.chain.table.Pretriangulated →
    GenuineHZeroKaroubian85 (Table.OriginalHZeroObj31 L.chain.table) →
    ExtendsTo W Z ι L

theorem actualPhysicalDGQuotientDescends85
    (pub : PublishedPhysicalDGUniversal85 k)
    {O U : Type (u+1)}
    {C V : HigherReconstruction.Periodic.Cat.{u} O}
    {D : HigherReconstruction.Periodic.Cat.{u} U}
    [Enriched k C] [Enriched k V] [Enriched k D]
    {A : DG k C} {W : DG k V} {q : Functor C V id} {L : DG k D}
    (v : Quotient A W q C.Intrinsic)
    (pre : A.chain.table.Pretriangulated) (preL : L.chain.table.Pretriangulated)
    (ra : GenuineOldPeriodicDGRead85 A) (rw : GenuineOldPeriodicDGRead85 W)
    (rt : GenuineOldPeriodicDGRead85 L)
    (chart : PhysicalLiteralDrinfeldChart85 v) :
    Descends A W q C.Intrinsic L :=
  descendsFromOrdinaryAndDrinfeld85 v.roofs rw.total
    (pub.ordinaryVerdier v pre preL ra rw rt chart) (pub.drinfeld162 v pre preL ra rw rt chart)

theorem actualPhysicalDGCompletionExtends85
    (pub : PublishedPhysicalDGUniversal85 k)
    {O I U : Type (u+1)}
    {V : HigherReconstruction.Periodic.Cat.{u} O}
    {K : HigherReconstruction.Periodic.Cat.{u} I}
    {D : HigherReconstruction.Periodic.Cat.{u} U}
    [Enriched k V] [Enriched k K] [Enriched k D]
    {W : DG k V} {Z : DG k K} {j : O → I} {ι : Functor V K j} {L : DG k D}
    (r : SplitClosure W Z ι)
    (rw : GenuineOldPeriodicDGRead85 W) (rz : GenuineOldPeriodicDGRead85 Z)
    (rt : GenuineOldPeriodicDGRead85 L)
    (pre : L.chain.table.Pretriangulated)
    (kar : GenuineHZeroKaroubian85 (Table.OriginalHZeroObj31 L.chain.table)) :
    ExtendsTo W Z ι L :=
  pub.keller410 r rw rz rt (actualIotaHasPhysicalMoritaCriterion85 r) pre kar

#print axioms actualQHasPhysicalLiteralChart85
#print axioms actualIotaHasPhysicalMoritaCriterion85
#print axioms actualPhysicalDGQuotientDescends85
#print axioms actualPhysicalDGCompletionExtends85
end HigherReconstruction.Periodic.Cat.DG
end
