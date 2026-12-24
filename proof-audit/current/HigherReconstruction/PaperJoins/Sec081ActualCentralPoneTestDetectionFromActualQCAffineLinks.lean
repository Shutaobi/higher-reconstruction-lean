import D5ActualPublishedThreeAffineQCGeneration
import D5ActualWholeCentralSameOriginalCech
import HigherReconstruction.PaperJoins.Sec081ActualGluedPoneLineAndClosedPushQC
import HigherReconstruction.PaperJoins.Sec081ActualQCTestNativeExceptionalDetection
import HigherReconstruction.PaperJoins.Sec081ActualQCTestFaithfulShiftDetection

/-! The actual QC-derived generator crosses the OLD-ZERO path of the SAME
original bundle. Only the actual QC test i_*O(-1) is read in the ambient
derived category. The degree-zero QC functors and their natural inclusion
reads are honest restricted-domain maps, never all-module-sheaf embeddings
into D_QCoh. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Generation
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas HROriginalPublishedCentralCut
open HROriginalPublishedIndependentCompleted HROriginalPublishedIndependentArc
universe u v w
set_option autoImplicit false
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 170000

/-- The derived affine adjoint data used by Stacks 0BQT. The original
underived unit is deliberately NOT another input here: the next theorem
uses the two previously chosen units of the same P. -/
structure NativeActualQCAdjacentDerivedData81 {X Y : Scheme.{u}}
    {D₀ D₁ : Type v} [Category.{w} D₀] [Category.{w} D₁]
    (g : Y ⟶ X)
    (F₀ : NativeActualQCModules X ⥤ D₀) (F₁ : NativeActualQCModules Y ⥤ D₁)
    (S₀ : ℤ→D₀⥤D₀) (S₁ : ℤ→D₁⥤D₁)
    (U : NativeActualQCModules X) (V : NativeActualQCModules Y)
    (_η : NativeActualRelativeSectionUnit g U.obj V.obj) where
  pull : D₀⥤D₁
  push : D₁⥤D₀
  adj : pull ⊣ push
  conservative : push.ReflectsIsomorphisms
  shift : ∀ n, S₁ n ⋙ push ≅ push ⋙ S₀ n
  same : pull.obj (F₀.obj U) ≅ F₁.obj V

def NativeActualQCAdjacentDerivedData81.link
    {X Y : Scheme.{u}} {D₀ D₁ : Type v} [Category.{w} D₀] [Category.{w} D₁]
    {F₀ : NativeActualQCModules X ⥤ D₀} {F₁ : NativeActualQCModules Y ⥤ D₁}
    {S₀ : ℤ→D₀⥤D₀} {S₁ : ℤ→D₁⥤D₁}
    {U : NativeActualQCModules X} {V : NativeActualQCModules Y} {g : Y ⟶ X}
    {η : NativeActualRelativeSectionUnit g U.obj V.obj}
    (L : NativeActualQCAdjacentDerivedData81 g F₀ F₁ S₀ S₁ U V η) :
    NativeActualQCDerivedAffineGenerationLink g F₀ F₁ S₀ S₁ U V where
  unit := η
  pull := L.pull
  push := L.push
  adj := L.adj
  conservativity := L.conservative
  shift := L.shift
  samePullback := L.same

variable {K : Type u} [Field K] [CharZero K] (c i : K) (hi : i^2=-1)


def originalCentralActualBundleQC81 (V : (publishedCompletedCentralSurface K c i hi).Modules)
    (f : ∀ a, NativeActualTPointwiseSplit V (nativeD5PublishedCentralOrderedAtlas K c i hi a)) :
    NativeActualQCModules (publishedCompletedCentralSurface K c i hi) :=
  nativeActualQCModule_of_pointwiseCover V (nativeD5PublishedCentralOrderedAtlas K c i hi)
    (nativeD5PublishedCentralOrderedAtlas_cover K c i hi) f

private theorem trueQCInclusionZeroRead81 {A B : Type v} [Category.{w} A] [Category.{w} B]
    [HasZeroMorphisms A] [HasZeroMorphisms B]
    (ι : A⥤B) [ι.PreservesZeroMorphisms] {X : A} {Z : B}
    (e : ι.obj X ≅ Z) (h : IsZero X) : IsZero Z := by
  have hId : 𝟙 (ι.obj X) = 0 := by
    rw [←ι.map_id X, h.eq_of_src (𝟙 X) (0 : X ⟶ X), ι.map_zero]
  letI : IsIso (0 : ι.obj X⟶ι.obj X) := by rw [←hId]; infer_instance
  have zeroI : IsZero (ι.obj X) := IsZero.of_mono_zero (ι.obj X) (ι.obj X)
  have hz : e.inv = 0 := zeroI.eq_of_tgt _ _
  have hZ : 𝟙 Z = 0 := by rw [←e.inv_hom_id, hz, zero_comp]
  letI : IsIso (0 : Z⟶Z) := by rw [←hZ]; infer_instance
  exact IsZero.of_mono_zero Z Z

variable {U : (independentOldRawScheme K).Modules}
variable {U₀ : (independentOldZeroCartanScheme K).Modules}
variable {T : (publishedIndependentCompleted K c i hi).Modules}
variable {V₀ Vt : (publishedCompletedCentralSurface K c i hi).Modules}
variable (P : NativeD5WholeCentralSameOriginalUnits K c i hi
  (U:=U) (U₀:=U₀) (T:=T) (V₀:=V₀) (Vt:=Vt))
variable (f₀ : ∀ a, NativeActualTPointwiseSplit V₀ (nativeD5PublishedCentralOrderedAtlas K c i hi a))

set_option maxHeartbeats 1500000 in
/-- Apply detection twice on the exact oldZero and zeroToCentral pullbacks.
For the requested exceptional curve only, transport hom-vanishing and
zero through the faithful shift-compatible inclusion of the actual
QC-derived category in the ambient derived category. -/
theorem originalCentralPoneTestDetectionFromActualQCAffineLinks81
    {D₀ D₁ D₂ D : Type v} [Category.{w} D₀] [Category.{w} D₁]
    [Category.{w} D₂] [Category.{w} D]
    [HasZeroMorphisms D₁] [HasZeroMorphisms D₂] [HasZeroMorphisms D]
    (F₀ : NativeActualQCModules (independentOldRawScheme K) ⥤ D₀)
    (F₁ : NativeActualQCModules (independentOldZeroCartanScheme K) ⥤ D₁)
    (F₂ : NativeActualQCModules (publishedCompletedCentralSurface K c i hi) ⥤ D₂)
    (S₀ : ℤ→D₀⥤D₀) (S₁ : ℤ→D₁⥤D₁) (S₂ : ℤ→D₂⥤D₂)
    (uQC : nativeActualAffineQC (independentOldRawScheme K) U)
    (u₀QC : nativeActualAffineQC (independentOldZeroCartanScheme K) U₀)
    (oldLink : NativeActualQCAdjacentDerivedData81 (independentOldZeroCartanToOld K)
      F₀ F₁ S₀ S₁ ⟨U,uQC⟩ ⟨U₀,u₀QC⟩ P.oldZero)
    (centralLink : NativeActualQCAdjacentDerivedData81 (publishedWholeCentralToOldZero K c i hi)
      F₁ F₂ S₁ S₂ ⟨U₀,u₀QC⟩ (originalCentralActualBundleQC81 c i hi V₀ f₀) P.zeroToCentral)
    (origin : Detects S₀ (F₀.obj ⟨U,uQC⟩))
    (embed : (publishedCompletedCentralSurface K c i hi).Modules ⥤ D) (S : ℤ→D⥤D)
    (incl : D₂⥤D) [incl.Faithful] [incl.PreservesZeroMorphisms]
    (degreeRead : F₂ ⋙ incl ≅ (nativeActualAffineQC (publishedCompletedCentralSurface K c i hi)).ι ⋙ embed)
    (shiftRead : ∀ n, S₂ n ⋙ incl ≅ incl ⋙ S n)
    (r : Fin 4)
    (closedPB : NativeClosedScalarPullback81.{u})
    (qcPush : NativeClosedDirectImageAffineQC81.{u}) :
    NativeCentralExceptionalPoneTestDetection81 c i hi r embed S V₀ := by
  let old := oldLink.link
  let cen := centralLink.link
  have gen := cen.detects (old.detects origin)
  intro L FL Z h
  let TV := originalCentralActualBundleQC81 c i hi V₀ f₀
  let TL : NativeActualQCModules (publishedCompletedCentralSurface K c i hi) :=
    ⟨actualCentralExceptionalPoneMinusOnePush81 c i hi r L,
      actualCentralPonePushAffineQC81 K c i hi r closedPB qcPush L FL⟩
  let eV : incl.obj (F₂.obj TV) ≅ embed.obj V₀ := degreeRead.app TV
  let eL : incl.obj (F₂.obj TL) ≅ Z := degreeRead.app TL
  have read (n : ℤ) : incl.obj ((S₂ n).obj (F₂.obj TL)) ≅ (S n).obj Z :=
    ((shiftRead n).app (F₂.obj TL)).trans ((S n).mapIso eL)
  exact actualQCDetectsViaFaithfulShiftAt81 incl S₂ S (F₂.obj TV) (F₂.obj TL)
    (embed.obj V₀) Z eV read gen (trueQCInclusionZeroRead81 incl eL) h

#print axioms NativeActualQCAdjacentDerivedData81.link
#print axioms originalCentralPoneTestDetectionFromActualQCAffineLinks81
end HigherReconstruction.D5ActualAffine
end
