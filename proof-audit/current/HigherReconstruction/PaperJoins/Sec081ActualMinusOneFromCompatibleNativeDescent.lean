import HigherReconstruction.PaperJoins.Sec081ActualOminusOneNativeSheafNonzeroAndGlobalSectionsVanish

/-!
The exact external leaf is Stacks, Lemma 6.33.4 (Tag 00AN):
glue modules with compatible descent data on an open cover. We use
it only for the free rank-one sheaves on the TWO named native charts
and their common open. There is no Čech vanishing, nonzero derived
object, tilting or reconstruction premise here.

On diagonal chart intersections the transition is the identity on
the whole affine chart. On mixed intersections and on every triple
which includes both charts it is the explicit unit of the original
native localization. Thus a compatible datum is measured by all
eight triple transitions on this common ring, with identity on the
unmixed triples already specified. The glued object and BOTH local
frames are the output of the standard descent theorem.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5ActualAffine
universe u
variable (K : Type u) [Field K]
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 1000000

local instance actualRankOneChartOpenForDescent81 (b : Bool) :
    IsOpenImmersion (lineInclude K b) := lineInclude_isOpen K b

private abbrev nativeDescentOpen81 (b : Bool) := (lineInclude K b).opensRange
private abbrev nativeDescentCommon81 := nativeDescentOpen81 K false ⊓ nativeDescentOpen81 K true

/-- Rank-one compatible descent datum on the actual original cover.
Each diagonal map is the identity on its whole chart (its unit
read on the common localization is one). Mixed maps and all mixed
triple intersections use the common open of the SAME two charts. -/
structure CompatibleNativePoneRankOneDescentDatum81 where
  transition : Bool→Bool→(LineCommonRing K)ˣ
  diagonal : ∀ b, transition b b=1
  inverse : ∀ a b, transition a b * transition b a=1
  cocycle : ∀ a b d, transition b d * transition a b=transition a d

def actualMinusOneNativeOverlapUnit81 : (LineCommonRing K)ˣ :=
  ⟨lineCommonInv K,lineCommonRead K (lineX K),
    (mul_comm _ _).trans (lineCommon_mul_inv K),
    lineCommon_mul_inv K⟩

private def actualMinusOneTransition81 : Bool→Bool→(LineCommonRing K)ˣ
  | false,false => 1
  | true,true => 1
  | true,false => actualMinusOneNativeOverlapUnit81 K
  | false,true => (actualMinusOneNativeOverlapUnit81 K)⁻¹

def actualMinusOneCompatibleDescentDatum81 : CompatibleNativePoneRankOneDescentDatum81 K where
  transition := actualMinusOneTransition81 K
  diagonal := by intro b; cases b <;> rfl
  inverse := by intro a b; cases a <;> cases b <;> simp [actualMinusOneTransition81]
  cocycle := by intro a b d; cases a <;> cases b <;> cases d <;> simp [actualMinusOneTransition81]

/-- The two actual multipliers inverse each other on the same
ordinary Laurent overlap. Both directions and the 8 cocycle cases
are certified, through the preceding compatible descent datum. -/
theorem actualMinusOneNativeTransitionReads81 :
    ((actualMinusOneCompatibleDescentDatum81 K).transition true false : LineCommonRing K)=lineCommonInv K ∧
    ((actualMinusOneCompatibleDescentDatum81 K).transition false true : LineCommonRing K)=lineCommonRead K (lineX K) ∧
    (lineCommonInv K * lineCommonRead K (lineX K)=1) ∧
    (lineCommonRead K (lineX K) * lineCommonInv K=1) ∧
    ∀ a b d, (actualMinusOneCompatibleDescentDatum81 K).transition b d *
      (actualMinusOneCompatibleDescentDatum81 K).transition a b =
      (actualMinusOneCompatibleDescentDatum81 K).transition a d := by
  exact ⟨rfl,rfl,(actualMinusOneNativeOverlapUnit81 K).val_inv,
    (actualMinusOneNativeOverlapUnit81 K).inv_val,
    (actualMinusOneCompatibleDescentDatum81 K).cocycle⟩

/-- What the standard descent theorem returns, before any
cohomology. There are rank-one local linear trivializations on
ALL subopens of each actual chart, compatible with restriction.
The three named affine coordinate reads give the exact gluing
multiplier. In particular this is a locally free module sheaf
on the actual marked line, not just an abstract vector-space pair. -/
structure ActualGluedNativePoneRankOneFrames81
    (d : CompatibleNativePoneRankOneDescentDatum81 K) (L : (markedP1 K).Modules) where
  localFrame : ∀ b : Bool, ∀ W : (markedP1 K).Opens, W≤nativeDescentOpen81 K b →
    chartSections W L ≃ₗ[chartRing W] chartRing W
  natural : ∀ (b : Bool) (W W' : (markedP1 K).Opens) (h : W≤nativeDescentOpen81 K b) (inc : W'≤W)
    (x : chartSections W L),
    localFrame b W' (inc.trans h) (L.val.map (homOfLE inc).op x)=
      ((markedP1 K).presheaf.map (homOfLE inc).op).hom (localFrame b W h x)
  left : chartSections (nativeDescentOpen81 K false) L ≃+ LineAffineRing K
  right : chartSections (nativeDescentOpen81 K true) L ≃+ LineAffineRing K
  common : chartSections (nativeDescentCommon81 K) L ≃+ LineCommonRing K
  leftRead : ∀ x, common (L.val.map (homOfLE (show nativeDescentCommon81 K≤nativeDescentOpen81 K false from inf_le_left)).op x) =
    lineCommonRead K (left x)
  rightRead : ∀ x, common (L.val.map (homOfLE (show nativeDescentCommon81 K≤nativeDescentOpen81 K true from inf_le_right)).op x) =
    (d.transition true false : LineCommonRing K)*lineOtherRead K (right x)

/-- This, and not a prescribed acyclic object, is the precise outside
descent input (Stacks 00AN on the named open cover): ANY compatible
rank-one datum on these charts is effective. It returns the glued
sheaf and its local frames, not results about their cohomology. -/
def NativePoneCompatibleRankOneDescent81 (K : Type u) [Field K] : Prop :=
  ∀ d : CompatibleNativePoneRankOneDescentDatum81 K,
    ∃ L : (markedP1 K).Modules, Nonempty (ActualGluedNativePoneRankOneFrames81 K d L)

def actualMarkedPoneMinusOneFramesFromGlued81
    {L : (markedP1 K).Modules}
    (F : ActualGluedNativePoneRankOneFrames81 K (actualMinusOneCompatibleDescentDatum81 K) L) :
    ActualMarkedP1MinusOneFrames81 K L where
  left := F.left
  right := F.right
  common := F.common
  leftRead := F.leftRead
  rightRead x := (F.rightRead x).trans (congrArg (fun z : LineCommonRing K => z*lineOtherRead K (F.right x))
    (actualMinusOneNativeTransitionReads81 K).1)

theorem actualMarkedPoneMinusOneExistsFromCompatibleDescent81
    (descent : NativePoneCompatibleRankOneDescent81 K) :
    ∃ L : (markedP1 K).Modules,
      Nonempty (ActualGluedNativePoneRankOneFrames81 K (actualMinusOneCompatibleDescentDatum81 K) L) ∧
      Nonempty (ActualMarkedP1MinusOneFrames81 K L) := by
  obtain ⟨L,⟨F⟩⟩ := descent (actualMinusOneCompatibleDescentDatum81 K)
  exact ⟨L,⟨F⟩,⟨actualMarkedPoneMinusOneFramesFromGlued81 K F⟩⟩

#print axioms actualMinusOneCompatibleDescentDatum81
#print axioms actualMinusOneNativeTransitionReads81
#print axioms actualMarkedPoneMinusOneExistsFromCompatibleDescent81
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
end
