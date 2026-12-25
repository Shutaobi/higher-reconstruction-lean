import HigherReconstruction.PaperJoins.Sec085FixedBoothActionThroughConstructedDrinfeldQuotient
import HigherReconstruction.PaperJoins.Sec085NativeStrictKellerKarLiftOnActualDGTables

/-! The fixed original Booth arrow, not a universal assertion about
unrelated roofs. From actual word contractions and a genuine chosen
Morita-trivial cofibration of this word quotient, one strict functor on
the fibrant replacement is constructed. Its restriction is exactly the
word extension, including all original chains and the marked epsilons.
If this is a chosen Karoubi chart (H⁰ retract-dense), the same functor
corestricts to the original thick(f Q) on every object, not just on Q.
No arbitrary old completion arrow is assumed to be a cofibration. -/
noncomputable section
namespace HigherReconstruction.Periodic.Cat.DG
open CategoryTheory HigherReconstruction.PointRecovery.Morita
open HigherReconstruction.PeifferBar.Adjoined (KellerTabuada410ModelFrame85)
open TableHomLift31 (liftTable liftTableHZeroDown31 strictConeHomLift31)
open Table.DrinfeldWordExpr31 (constructedLiteralDrinfeld31)
universe u
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000
variable {k : Type u} [Field k] {O U : Type (u+1)}
  {C : HigherReconstruction.Periodic.Cat.{u} O} {D : HigherReconstruction.Periodic.Cat.{u} U}
  [Enriched k C] [Enriched k D] {A : DG k C} {L : DG k D} {f : O → U} {F : Functor C D f}

abbrev actualNativePhysicalAmbientTable85 (L : DG k D) : NativeLargeDGCat85 k :=
  ⟨U,liftTable L.chain.table⟩

abbrev actualNativeIntrinsicLiteralWordSource85 (A : DG k C) : NativeLargeDGCat85 k :=
  ⟨O,(constructedLiteralDrinfeld31 (liftTable A.chain.table) C.Intrinsic).dg⟩

/-- The target retract property is a theorem of the actual old
cohomological presentation and its homogeneous Hom-universe lift. -/
theorem actualLiftedPhysicalThickIsHZeroRetractClosed85 (L : DG k D)
    (P : U → Prop) (t : D.Thick P) :
    NativeHZeroRetractClosed85 (actualNativePhysicalAmbientTable85 L) P := by
  intro x y i r hir hy
  let J := liftTableHZeroDown31 L.chain.table
  let a : L.chain.table.Hom x y 0 := J.map i
  let b : L.chain.table.Hom y x 0 := J.map r
  have h : L.chain.table.comp (zero_add (0:ℤ)) b a = L.chain.table.ident x :=
    (J.map_comp i r).symm.trans ((congrArg J.map hir).trans (J.map_id _))
  refine t.split (s:=0) (i:=(L.zeroClass x y a).val) (p:=(L.zeroClass y x b).val)
    (L.zeroClass x y a).property (by simpa only [neg_zero] using (L.zeroClass y x b).property) ?_ hy
  exact (L.composeClass b a).symm.trans
    ((congrArg (fun v => (L.zeroClass x x v).val) h).trans (L.unitClass x))

/-- A genuine object of output; no arbitrary finished record is an
input to the construction below. Free-source arrows and contractions are
retained through wordRestriction, and the equality at j is strict
equality of both objects and chain maps. -/
structure ActualOriginalBoothTwoStepStrict85 {Q : O} (x : Action A L F Q)
    (Z : NativeLargeDGCat85 k) (j : actualNativeIntrinsicLiteralWordSource85 A ⟶ Z) where
  epsilon : ∀ w, C.Intrinsic w →
    ((liftTable L.chain.table).hom (f w) (f w)).X (-1)
  delta : ∀ w h, ((liftTable L.chain.table).hom (f w) (f w)).d (-1) (epsilon w h) =
    (liftTable L.chain.table).id (f w)
  wordRestriction : Table.ExactDrinfeldStrictExtension31
    (constructedLiteralDrinfeld31 (liftTable A.chain.table) C.Intrinsic).ingress
    (strictConeHomLift31 (actualStrictConeFunctorFromOldDGArrow85 x.arrow))
    (constructedLiteralDrinfeld31 (liftTable A.chain.table) C.Intrinsic).epsilon epsilon
  extension : Z ⟶ actualNativePhysicalAmbientTable85 L
  atChosenKar : j ≫ extension =
    (⟨f,wordRestriction.extension⟩ :
      NativeLargeDGMap85 (actualNativeIntrinsicLiteralWordSource85 A) (actualNativePhysicalAmbientTable85 L))
  lands : ∀ z, D.thickOf (f Q) (extension.obj z)

/-- For this actual fixed action there are no Descends or ExtendsTo
parameters. The Morita lift is on exactly the quotient by its real
intrinsic kernel; density specifies only that the chosen source chart is
the H⁰ idempotent completion, as opposed to an arbitrary hull. -/
theorem actualOriginalBoothSurvivesBothPhysicalWordAndKaroubi85 {Q : O} (x : Action A L F Q)
    (K : KellerTabuada410ModelFrame85 (NativeLargeDGCat85 k)) (Z : NativeLargeDGCat85 k)
    (j : actualNativeIntrinsicLiteralWordSource85 A ⟶ Z)
    (hj : K.trivialCof j) (dense : NativeKarHZeroDense85 j)
    (fibrant : K.MoritaFibrant (actualNativePhysicalAmbientTable85 L)) :
    Nonempty (ActualOriginalBoothTwoStepStrict85 x Z j) := by
  have killed (w : O) (hw : C.Intrinsic w) : D.IsZero (f w) :=
    ((x.arrow.recovers x.generator x.booth x.period).intrinsic_kernel w).mp hw
  obtain ⟨eps,deps,⟨e⟩⟩ := actualFixedKillingArrowHasLiteralDrinfeldRestriction85 x.arrow killed
  let g : NativeLargeDGMap85 (actualNativeIntrinsicLiteralWordSource85 A)
      (actualNativePhysicalAmbientTable85 L) := ⟨f,e.extension⟩
  let H := nativeStrictKellerKarLift85 K j hj g fibrant
  refine ⟨⟨eps,deps,e,H.val,H.property,?_⟩⟩
  exact actualStrictKarLiftLandsInSameRetractClosure85 j g H.val H.property dense (D.thickOf (f Q))
    (actualLiftedPhysicalThickIsHZeroRetractClosed85 L _ (D.thickOf_thick _))
    (fun w => F.lands x.generator w)

/-- Corestrict exactly the constructed H, without choosing a preimage
of any H⁰ map or changing a single homogeneous cochain. -/
def actualOriginalTwoStepKaroubiToSamePhysicalThick85 {Q : O} (x : Action A L F Q)
    {Z : NativeLargeDGCat85 k} {j : actualNativeIntrinsicLiteralWordSource85 A ⟶ Z}
    (h : ActualOriginalBoothTwoStepStrict85 x Z j) :
    Z ⟶ actualNativePhysicalAmbientTable85 (L.full (D.thickOf (f Q))) where
  obj z := ⟨h.extension.obj z,h.lands z⟩
  strict := {
    map := h.extension.strict.map
    unit := h.extension.strict.unit
    comp := h.extension.strict.comp }

#print axioms actualLiftedPhysicalThickIsHZeroRetractClosed85
#print axioms actualOriginalBoothSurvivesBothPhysicalWordAndKaroubi85
#print axioms actualOriginalTwoStepKaroubiToSamePhysicalThick85
end HigherReconstruction.Periodic.Cat.DG
end