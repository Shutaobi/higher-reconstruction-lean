import D5ActualCompletedEndFromGeometricDualityZero
import D5ActualContractionGlobalFreeSplit
import HigherReconstruction.PaperJoins.Sec081OriginalSectionsThroughFreeProjector
import HigherReconstruction.GMDepth
import HigherReconstruction.GHNonfree
import HigherReconstruction.GLTriple
import HigherReconstruction.PaperJoins.Sec081ActualEndPositiveExtFromNamedCrepantGDAndSameTraceCech

/-! The MCM conclusion on the actual complement of the original O unit,
using the named separate degree-zero and positive crepant duality
comparisons. The complement is ker Γ(p) with the literal base normalisation.
The actual End action comes from the same #4066 geometric q, and the
linear retract of this actual End is its original free-column evaluation.
No abstract replacement module, whole-chart free trivialisation or
assumed End-action bijectivity. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMSixCompletedGlued HROriginalKMSixCompletedContraction
open HROriginalKMCompletedNoetherianInput
open FiniteQuotient.Recognition.Periodic
open Moment.Transfer
universe u
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 300000
attribute [local instance] HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.local_ring
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i^2=-1)
local notation "X" => originalSixCompletedGlued K c i hi
local notation "R₀" => Local.BaseRing c
local notation "π" => originalSixCompletedContraction K c i hi
local notation "a" => nativeActualContractionGammaHom π
local notation "O" => nativeD5CompletedSixOrderedAtlas K c i hi
variable (T : (originalSixCompletedGlued K c i hi).Modules)
variable (point : ∀ s,NativeActualTPointwiseSplit T (nativeD5CompletedSixOrderedAtlas K c i hi s))
variable (j : nativeStructureModule (originalSixCompletedGlued K c i hi)⟶T)
variable (p : T⟶nativeStructureModule (originalSixCompletedGlued K c i hi))
variable (split : j≫p=𝟙 _)

theorem nativeActualD5ComplementMCMFromOwnZeroAndPositiveDuality81
    (tag0316 : AdicCompletionNoetherian0316.{u})
    (topIso : IsIso (originalSixCompletedContraction K c i hi).appTop)
    (fin : letI := nativeActualGlobalEndBaseAlgebra a T; Module.Finite R₀ (End T))
    (zeroGD : letI := nativeActualGlobalEndBaseAlgebra a T
      letI : ∀ s,Module R₀ (NativeActualCechCovectorSlot O T s) :=
        fun s => nativeActualCechCovectorBaseModule a O T s
      Nonempty (Module.Dual R₀ (End T)≃ₗ[R₀]
        ↥(nativeD5CompletedActualTraceZeroCycles K c i hi T point)))
    (posGD : letI : IsNoetherianRing R₀ := actualD5CompletedTarget_noetherian_of_tag0316 c tag0316
      (nativeD5CompletedSixLocalizedFaces K c i hi T point).NativeActualPositiveGrothendieckDualityInput81 a fin)
    (ex : ∀ n : ℕ,Function.Exact
      ((nativeD5CompletedSixLocalizedFaces K c i hi T point).signedEndDelta a n)
      ((nativeD5CompletedSixLocalizedFaces K c i hi T point).signedEndDelta a (n+1)))
    (e : Option Moment.V→End T) (mc : Restriction.McKay e) :
    letI := nativeActualGlobalSectionBaseModule a T
    let F := nativeActualContractionGlobalFreeSplit π topIso j p split
    Module.Finite R₀ (LinearMap.ker F.proj) ∧
      Depth.AtLeast R₀ (LinearMap.ker F.proj) 3 := by
  letI : IsNoetherianRing R₀ := actualD5CompletedTarget_noetherian_of_tag0316 c tag0316
  letI := nativeActualGlobalEndBaseAlgebra a T
  letI := nativeActualGlobalSectionBaseModule a T
  letI := fin
  letI : ∀ s,Module R₀ (NativeActualCechCovectorSlot O T s) :=
    fun s => nativeActualCechCovectorBaseModule a O T s
  let P := nativeD5CompletedSixLocalizedFaces K c i hi T point
  let F := nativeActualContractionGlobalFreeSplit π topIso j p split
  let W := NativeActualGlobalSections T
  let M := LinearMap.ker F.proj
  let d0 := Classical.choice zeroGD
  let self : End T≃ₗ[R₀] Module.Dual R₀ (End T) :=
    (P.traceZeroEquivOfActualGlobalEnd a (nativeD5CompletedSixOrderedAtlas_cover K c i hi)
      (nativeD5CompletedSixCechZeroOverlap K c i hi T point)).trans d0.symm
  have van := P.originalActualFiniteEndAllPositiveExtFromOwnTraceCech81 a fin posGD ex
  have ext1 := Depth.Trace.positive_vanish R₀ 0 (End T) (van 0)
  have qb := nativeD5CompletedEndPush_bijective_of_named_actual_duality_zero K c i hi
    tag0316 T point j p split fin zeroGD
  let q := AlgEquiv.ofBijective (nativeActualGlobalEndPush a T) qb
  let J := nativeActualOriginalGlobalSectionColumn a p
  let E : End T→ₗ[R₀]W := (LinearMap.applyₗ (R:=R₀) (originalFreeUnitVector81 j)).comp
    (nativeActualGlobalEndPush a T).toLinearMap
  have je : E.comp J=LinearMap.id := by
    apply LinearMap.ext
    intro w
    exact nativeActualOriginalGlobalSectionColumn_reads a p j split w
  letI : Module.Finite R₀ W := Module.Finite.of_surjective E (fun w => ⟨J w,DFunLike.congr_fun je w⟩)
  have nfree : ¬ Module.Free R₀ W := Restriction.nonfree q.toRingEquiv mc
  haveI : Nontrivial M := by
    by_contra! hh
    letI : Unique M := @uniqueOfSubsingleton _ hh 0
    let iso : W≃ₗ[R₀]R₀ := F.coordinates.trans LinearEquiv.prodUnique
    exact nfree (Module.Free.of_equiv iso.symm)
  let I : M→ₗ[R₀]End T := J.comp M.subtype
  let L : End T→ₗ[R₀]M := F.toComplement.comp E
  have spl : L.comp I=LinearMap.id := by
    apply LinearMap.ext
    intro m
    change F.toComplement (E (J m.val))=m
    have he : E (J m.val) = m.val := DFunLike.congr_fun je m.val
    rw [he]
    apply Subtype.ext
    change m.val-F.inc (F.proj m.val)=m.val
    rw [LinearMap.mem_ker.mp m.property,map_zero,sub_zero]
  letI fM : Module.Finite R₀ M := Module.Finite.of_surjective L (fun m => ⟨I m,DFunLike.congr_fun spl m⟩)
  exact ⟨fM,(Depth.Trace.on_retract self ext1 (Local.depth_three c) (Local.in_maximal c) I L spl).2⟩

#print axioms nativeActualD5ComplementMCMFromOwnZeroAndPositiveDuality81
end HigherReconstruction.D5ActualAffine
end
