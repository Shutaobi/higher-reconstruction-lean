import HigherReconstruction.PaperJoins.Sec085ActualIntrinsicFullDGPretriangulatedOnSameOldSource
import HigherReconstruction.DiagonalBRTVDrinfeld34PublishedLiteralPretriangulated31
import HigherReconstruction.DiagonalBRTVDrinfeldWordExprActualLiteral31
import HigherReconstruction.DiagonalBRTVTableHomLiftHZero31

/-! The actual representable cone at the *given first arrow* is exactly
the denominator predicate of the native old source. Transferring across
Hom-up preserves the same cone label. The final Drinfeld localization
result is on the literal finite-word quotient by the original Intrinsic
objects; no assertion for an arbitrary chosen old q or arbitrary Dist. -/
noncomputable section
namespace HigherReconstruction.Periodic.Cat.DG
open CategoryTheory HigherReconstruction.PointRecovery.Morita
open HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open TableHomLift31 (liftTable liftTableHZeroUp31 liftHZeroEquiv31
  liftHZeroEquiv31_cls upTest31 downTest31 upTest_represents31 downTest_represents31)
open Table.DrinfeldWordExpr31 (constructedLiteralDrinfeld31 constructedLiteralDrinfeldCarrier31)
universe u v w
set_option autoImplicit false
set_option maxRecDepth 7600
set_option maxHeartbeats 1100000
variable {k : Type u} [Field k]

theorem actualNativeDenIffMarkedRepresentableConeAtSameArrow85
    {O : Type v} (T : Table.{u,u,v} k O) (P : O → Prop) {X Y : O} (a : T.Hom X Y 0) :
    (actualNativeTestPeriodicCat31 T).Den P (actualNativeTestPeriodicGrade31 T X Y 0 a).val ↔
      ∃ Z, T.ConeOverClass31 a Z ∧ P Z := by
  constructor
  · rintro ⟨Z,b,d,t,hP⟩
    obtain ⟨c,hc,ha,_,_⟩ := t.dist
    refine ⟨Z,⟨c,?_,hc⟩,hP⟩
    apply (actualNativeTestPeriodicGrade31 T X Y 0).injective
    exact Subtype.ext ha.symm
  · rintro ⟨Z,⟨c,h,hc⟩,hZ⟩
    subst a
    exact ⟨Z,_,_,nativeTestPeriodicTriangle21 c hc,hZ⟩

theorem actualHomUpDownPreserveEachRepresentedCone85 {O : Type w} (T : Table.{u,v,w} k O)
    {X Y : O} (a : T.Hom X Y 0) (Z : O) :
    (liftTable T).ConeOverClass31 (liftHZeroEquiv31 T X Y a) Z ↔ T.ConeOverClass31 a Z := by
  constructor
  · rintro ⟨c,hc,hr⟩
    refine ⟨downTest31 c,?_,downTest_represents31 c hr⟩
    apply (liftHZeroEquiv31 T X Y).injective
    exact (liftHZeroEquiv31_cls T (downTest31 c).f).trans hc
  · rintro ⟨c,hc,hr⟩
    exact ⟨upTest31 c,(liftHZeroEquiv31_cls T c.f).symm.trans
      (congrArg (fun b => liftHZeroEquiv31 T X Y b) hc),upTest_represents31 hr⟩

/-- Verdier denominator on the actual homogeneous a, including the
mark P. This does not infer an unrelated old Den from object labels. -/
theorem actualNativeDenIsLiteralSizeRaisedDrinfeldFamily85
    {O : Type (u+1)} (T : Table.{u,u,u+1} k O) (P : O → Prop) {X Y : O} (a : T.Hom X Y 0) :
    (actualNativeTestPeriodicCat31 T).Den P (actualNativeTestPeriodicGrade31 T X Y 0 a).val ↔
      (Table.drinfeld34RepresentedConeFamily31 (liftTable T) P).inverseImage
        (liftTableHZeroUp31 T)
        (show (⟨X⟩ : Table.OriginalHZeroObj31 T) ⟶ ⟨Y⟩ from a) := by
  rw [actualNativeDenIffMarkedRepresentableConeAtSameArrow85]
  change (∃ Z, T.ConeOverClass31 a Z ∧ P Z) ↔
    ∃ Z, (liftTable T).ConeOverClass31 (liftHZeroEquiv31 T X Y a) Z ∧ P Z
  constructor
  · rintro ⟨z,ht,hp⟩
    exact ⟨z,(actualHomUpDownPreserveEachRepresentedCone85 T a z).mpr ht,hp⟩
  · rintro ⟨z,ht,hp⟩
    exact ⟨z,(actualHomUpDownPreserveEachRepresentedCone85 T a z).mp ht,hp⟩

/-- The actual Drinfeld 3.4 H⁰ localization. The input is the named
uniform theorem, not the claimed verdict about this individual q. The
intrinsic marked pretriangulation and literal carrier are constructed. -/
theorem actualLiteralBoothQHZeroLocalizationForIntrinsic85
    {O : Type (u+1)} {C : HigherReconstruction.Periodic.Cat.{u} O} [Enriched k C]
    (A : DG k C) (pre : A.chain.table.Pretriangulated)
    (dr : Table.Drinfeld34PublishedLiteralPretriangulated31 k) :
    (Table.drinfeld34LiteralHZeroIngress31
      (constructedLiteralDrinfeld31 (liftTable A.chain.table) C.Intrinsic)).IsLocalization
      (Table.drinfeld34RepresentedConeFamily31 (liftTable A.chain.table) C.Intrinsic) :=
  dr _ _ _ (constructedLiteralDrinfeldCarrier31 (liftTable A.chain.table) C.Intrinsic)
    (TableHomLift31.liftTable_pretriangulated31 pre) (actualLiftedOldIntrinsicFullDGIsPretriangulated85 A pre)

#print axioms actualNativeDenIffMarkedRepresentableConeAtSameArrow85
#print axioms actualHomUpDownPreserveEachRepresentedCone85
#print axioms actualNativeDenIsLiteralSizeRaisedDrinfeldFamily85
#print axioms actualLiteralBoothQHZeroLocalizationForIntrinsic85
end HigherReconstruction.Periodic.Cat.DG
end