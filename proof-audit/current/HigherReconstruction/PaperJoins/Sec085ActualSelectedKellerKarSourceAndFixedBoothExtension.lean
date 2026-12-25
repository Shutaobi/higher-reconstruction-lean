import HigherReconstruction.PaperJoins.Sec085OriginalBoothTwoStepStrictOnLiteralDrinfeldAndKaroubi
import HigherReconstruction.PaperJoins.Sec085ActualIntrinsicFullDGPretriangulatedOnSameOldSource
import HigherReconstruction.PaperJoins.Sec085Keller410MarkedStrictFunctorAtSpecifiedAction
import HigherReconstruction.DiagonalBRTVTableHomLiftEquivalence31

/-! Select the second source independent of a Booth functor or target.
The only uniform model inputs below are the ordinary small dg-category
factorization into trivial cofibration and fibrant target, Keller §4.6
(Thm 4.10 and the subsequent description of per_dg), and Drinfeld
Thm 3.4 on a genuinely literal finite-word quotient. Neither contract
mentions any Booth input, any fixed comparison, any desired H, or the
old incomplete source model. Nonempty hypotheses exclude the empty
zero-free table from the project's cone/shift-only definition of pretr. -/
noncomputable section
namespace HigherReconstruction.Periodic.Cat.DG
open CategoryTheory HigherReconstruction.PointRecovery.Morita
open HigherReconstruction.PeifferBar.Adjoined
open TableHomLift31 (liftTable liftTableHZeroDown31 liftHZeroEquiv31 liftTable_pretriangulated31)
open Table.DrinfeldWordExpr31 (constructedLiteralDrinfeld31)
universe u
set_option autoImplicit false
set_option maxRecDepth 8600
set_option maxHeartbeats 800000
variable {k : Type u} [Field k]

/-- External ordinary, functor-independent model-theoretic statements:
factor W→*; recognize a Morita-fibrant object; when W is already
pretriangulated, per(W) is the idempotent completion of H⁰(W), via the
same regular Yoneda inclusion/weak equivalence j. In particular every
new object is a degree-zero retract of some j(w). -/
structure NativeKellerFactorAndPerfectRead85
    (K : KellerTabuada410ModelFrame85 (NativeLargeDGCat85 k)) : Prop where
  factor (W : NativeLargeDGCat85 k) : ∃ (Z : NativeLargeDGCat85 k) (j : W ⟶ Z),
    K.trivialCof j ∧ K.MoritaFibrant Z
  fibrant (Y : NativeLargeDGCat85 k) : Nonempty Y.Obj → Y.dg.Pretriangulated →
    GenuineHZeroKaroubian85 (Table.OriginalHZeroObj31 Y.dg) → K.MoritaFibrant Y
  dense {W Z : NativeLargeDGCat85 k} (j : W ⟶ Z) : Nonempty W.Obj →
    W.dg.Pretriangulated → K.trivialCof j → K.MoritaFibrant Z → NativeKarHZeroDense85 j

/-- The source is deliberately the genuine constructed quotient, not an
arbitrary old q. Over the field every Hom complex is homotopically flat.
Drinfeld 3.4 identifies the triangulated hull with the Verdier quotient;
its objects already come from the pretriangulated ambient category. -/
def Drinfeld34PretriangulationOnActualWord85 (k : Type u) [Field k] : Prop :=
  ∀ {O : Type (u+1)} (T : Table.{u,u+1,u+1} k O) (N : O → Prop),
    Nonempty O → T.Pretriangulated → (T.full (fun X : Subtype N => X.val)).Pretriangulated →
      (constructedLiteralDrinfeld31 T N).dg.Pretriangulated

/-- Lift to the single Hom universe used by the actual strict category:
this is identity on labels and bijective on the true H⁰ maps. -/
theorem actualKellerFibrantLiftedPhysicalAmbient85
    (K : KellerTabuada410ModelFrame85 (NativeLargeDGCat85 k)) (m : NativeKellerFactorAndPerfectRead85 K)
    {U : Type (u+1)} {D : HigherReconstruction.Periodic.Cat.{u} U} [Enriched k D] (L : DG k D)
    (point : U) (pre : L.chain.table.Pretriangulated)
    (kar : GenuineHZeroKaroubian85 (Table.OriginalHZeroObj31 L.chain.table)) :
    K.MoritaFibrant (actualNativePhysicalAmbientTable85 L) := by
  exact m.fibrant _ ⟨point⟩ (liftTable_pretriangulated31 pre)
    (actualOriginalKaroubiAfterEquivalence85 (TableHomLift31.liftTableHZeroEquivalence31 L.chain.table) kar)

/-- Same replacement for every action on a given source A. The proof
that Intrinsic is pretriangulated is not included in the external
Drinfeld input. No need to name or supply the individual (Z,j). -/
theorem actualKellerSelectsOneKarForIntrinsicWordSource85
    (K : KellerTabuada410ModelFrame85 (NativeLargeDGCat85 k)) (m : NativeKellerFactorAndPerfectRead85 K)
    (dr : Drinfeld34PretriangulationOnActualWord85 k) {O : Type (u+1)}
    {C : HigherReconstruction.Periodic.Cat.{u} O} [Enriched k C] (A : DG k C) (point : O)
    (pre : A.chain.table.Pretriangulated) :
    ∃ (Z : NativeLargeDGCat85 k) (j : actualNativeIntrinsicLiteralWordSource85 A ⟶ Z),
      K.trivialCof j ∧ K.MoritaFibrant Z ∧ NativeKarHZeroDense85 j := by
  let W := actualNativeIntrinsicLiteralWordSource85 A
  have hpre : W.dg.Pretriangulated :=
    dr (liftTable A.chain.table) C.Intrinsic ⟨point⟩ (liftTable_pretriangulated31 pre)
      (actualLiftedOldIntrinsicFullDGIsPretriangulated85 A pre)
  obtain ⟨Z,j,hj,hz⟩ := m.factor W
  exact ⟨Z,j,hj,hz,m.dense j ⟨point⟩ hpre hj hz⟩

/-- An actual result for the fixed original Booth action up to literal
dg and chosen model. We select, rather than assume, the source and the
morphism j. Both ambient pre/kar are ordinary target properties, not
an extension/descent axiom. -/
theorem actualFixedBoothActionThroughSelectedCanonicalKar85
    (K : KellerTabuada410ModelFrame85 (NativeLargeDGCat85 k)) (m : NativeKellerFactorAndPerfectRead85 K)
    (dr : Drinfeld34PretriangulationOnActualWord85 k)
    {O U : Type (u+1)} {C : HigherReconstruction.Periodic.Cat.{u} O}
    {D : HigherReconstruction.Periodic.Cat.{u} U} [Enriched k C] [Enriched k D]
    {A : DG k C} {L : DG k D} {f : O → U} {F : Functor C D f} {Q : O}
    (x : Action A L F Q) (pre : A.chain.table.Pretriangulated)
    (preY : L.chain.table.Pretriangulated)
    (karY : GenuineHZeroKaroubian85 (Table.OriginalHZeroObj31 L.chain.table)) :
    ∃ (Z : NativeLargeDGCat85 k) (j : actualNativeIntrinsicLiteralWordSource85 A ⟶ Z),
      K.trivialCof j ∧ K.MoritaFibrant Z ∧ NativeKarHZeroDense85 j ∧
        Nonempty (ActualOriginalBoothTwoStepStrict85 x Z j) := by
  obtain ⟨Z,j,hj,hz,dense⟩ := actualKellerSelectsOneKarForIntrinsicWordSource85 K m dr A Q pre
  exact ⟨Z,j,hj,hz,dense,actualOriginalBoothSurvivesBothPhysicalWordAndKaroubi85 x K Z j hj dense
    (actualKellerFibrantLiftedPhysicalAmbient85 K m L (f Q) preY karY)⟩

#print axioms actualKellerFibrantLiftedPhysicalAmbient85
#print axioms actualKellerSelectsOneKarForIntrinsicWordSource85
#print axioms actualFixedBoothActionThroughSelectedCanonicalKar85
end HigherReconstruction.Periodic.Cat.DG
end