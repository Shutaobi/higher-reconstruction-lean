import HigherReconstruction.PaperJoins.Sec081OriginalGammaRankOneMarkAndFiniteFromSameOppositeMcKayEnd
import HigherReconstruction.PaperJoins.Sec081ActualCentralOriginalNonzeroAcyclicFromNativePone
import D5ActualWholeCentralSameOriginalSplit
import D5ActualOriginalKarMarkedChoice

/-! Produce the nonprojective ACTUAL Γ(V₀) of the original zero-Cartan
path, with its literal free rank-one action. The named original central
tilting object and one genuine McKay opposite End comparison are
unchanged. No independent l, v, rank-one mark, nonprojective or nil input. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeD5WholeCentralSameOriginalUnits
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Generation
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas HROriginalPublishedCentralCut
open HROriginalPublishedIndependentCompleted HROriginalPublishedIndependentArc Moment.Transfer.GeometryMap.Reduction
universe u v w
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 190000
variable {K : Type u} [Field K] [CharZero K] {c i : K} {hi : i^2=-1}
variable {U : (independentOldRawScheme K).Modules}
variable {U₀ : (independentOldZeroCartanScheme K).Modules}
variable {T : (publishedIndependentCompleted K c i hi).Modules}
variable {V₀ Vt : (publishedCompletedCentralSurface K c i hi).Modules}
variable (P : NativeD5WholeCentralSameOriginalUnits K c i hi
  (U:=U) (U₀:=U₀) (T:=T) (V₀:=V₀) (Vt:=Vt))
variable (f₀ : ∀ a,NativeActualTPointwiseSplit V₀ (nativeD5PublishedCentralOrderedAtlas K c i hi a))
variable (Kar : NativeActualOriginalKarMarkedChoice U)
local notation "Y" => publishedCompletedCentralSurface K c i hi
local notation "R" => centralRing K

theorem originalZeroCartanActualFreeSplitReadsSameMark81 :
    let η := nativeD5WholeCentralUnitViaOriginalZero K c i hi P.oldZero P.zeroToCentral
    let j := η.pulledUnitInclusion Kar.unit
    ∃ p : V₀ ⟶ nativeStructureModule Y,
      j≫p=𝟙 _ ∧ End.of (p≫j)=P.actualCentralOrigZeroMark f₀ Kar.unit Kar.projection := by
  let L := nativeD5PublishedCentralOrderedAtlas K c i hi
  let a (s : Intersection 6 0) : Fin 6 := (Finset.card_eq_one.mp s.property).choose
  have slot (s : Intersection 6 0) : s = nativeActualCechZeroSlot (a s) :=
    Subtype.ext (Finset.card_eq_one.mp s.property).choose_spec
  let A (s : Intersection 6 0) := nativeD5PublishedCentralChartObject K c i hi (a s)
  let κ (s : Intersection 6 0) : Spec (A s)⟶Y := nativeD5PublishedCentralChartIncl K c i hi (a s)
  letI : ∀ s,IsOpenImmersion (κ s) := fun s => nativeD5PublishedCentralChartIncl_open K c i hi (a s)
  have ropen (s : Intersection 6 0) : nativeActualCechZeroOpen L s = (κ s).opensRange :=
    (congrArg (nativeActualCechZeroOpen L) (slot s)).trans (nativeActualCechZeroOpen_mk L (a s))
  let η := nativeD5WholeCentralUnitViaOriginalZero K c i hi P.oldZero P.zeroToCentral
  exact actualPulledOriginalMark_has_global_split η P.asCechComparison.same
    P.asCechComparison.first (nativeD5PublishedCentralCechFaces K c i hi V₀ f₀) (nativeD5PublishedCentralGamma K c i hi)
    (nativeD5PublishedCentralOrderedAtlas_cover K c i hi) (nativeD5PublishedCentralCechZeroOverlap K c i hi V₀ f₀)
    κ ropen (fun s => f₀ (a s)) Kar.unit Kar.projection Kar.isSplit

/-- Actual closed-deletion witness on the SAME original V₀, not an
independently picked contraction or matrix algebra. The ordinary
natural Γ action is an algebra equivalence and its physical original
free mark is rank-one; the SAME Γ is nonprojective. -/
theorem originalZeroCartanActualGammaNonprojectiveWithFreeRankOne81
    {N : Type u} [AddCommGroup N] [Module R N] [Module.IsReflexive R N]
    (l : N→ₗ[R]R) (v : N) (lv : l v=1)
    (φ : letI := nativeActualGlobalEndBaseAlgebra (nativeD5PublishedCentralGamma K c i hi) V₀
      End V₀≃ₐ[R](Module.End R N)ᵐᵒᵖ)
    (free : φ (P.actualCentralOrigZeroMark f₀ Kar.unit Kar.projection)=MulOpposite.op (originalMarkedRankOneOp81 l v))
    (finiteEnd : letI := nativeActualGlobalEndBaseAlgebra (nativeD5PublishedCentralGamma K c i hi) V₀
      Module.Finite R (End V₀))
    {D : Type v} [Category.{w} D] [Preadditive D]
    (embed : (Y).Modules⥤D) [Functor.Additive embed] [embed.ReflectsIsomorphisms]
    (S : ℤ→D⥤D) (detect : Detects S (embed.obj V₀))
    (closedPB : NativeClosedScalarPullback81.{u})
    (descent : NativePoneCompatibleRankOneDescent81 K)
    (r : Fin 4)
    (comparison : NativeCentralExceptionalPoneAffineCechComparison81 c i hi r embed S) :
    let a := nativeD5PublishedCentralGamma K c i hi
    letI := nativeActualGlobalSectionBaseModule a V₀
    letI := nativeActualGlobalEndBaseAlgebra a V₀
    ∃ (ℓ : NativeActualGlobalSections V₀→ₗ[R]R) (z : NativeActualGlobalSections V₀),
      ℓ z=1 ∧ Function.Bijective (nativeActualGlobalEndPush a V₀) ∧
      nativeActualGlobalEndPush a V₀ (P.actualCentralOrigZeroMark f₀ Kar.unit Kar.projection)=originalMarkedRankOneOp81 ℓ z ∧
      ¬ Module.Projective R (NativeActualGlobalSections V₀) := by
  let a := nativeD5PublishedCentralGamma K c i hi
  letI := nativeActualGlobalSectionBaseModule a V₀
  letI := nativeActualGlobalEndBaseAlgebra a V₀
  let η := nativeD5WholeCentralUnitViaOriginalZero K c i hi P.oldZero P.zeroToCentral
  let j := η.pulledUnitInclusion Kar.unit
  obtain ⟨p,split,m⟩ := P.originalZeroCartanActualFreeSplitReadsSameMark81 f₀ Kar
  have mm : φ (End.of (p≫j))=MulOpposite.op (originalMarkedRankOneOp81 l v) :=
    (congrArg φ m).trans free
  obtain ⟨ℓ,unit,hq,mark,fin⟩ := originalActualGammaNaturalRankOneAndFiniteFromSameMarkedOpposite81
    a j p split l v lv φ mm finiteEnd
  let z := originalFreeUnitVector81 j
  letI := fin
  obtain ⟨Z,acyclic,nonzero⟩ := originalCentralActualNonzeroAcyclicObjectFromNativePone81
    c i hi r embed S closedPB descent comparison
  let qΓ := AlgEquiv.ofBijective (nativeActualGlobalEndPush a V₀) hq
  have np := originalCentralDetectsAndNonzeroAcyclicTestForceNonprojective81
    a j p ℓ z unit qΓ mark embed S detect Z acyclic nonzero
  exact ⟨ℓ,z,unit,hq,(congrArg (nativeActualGlobalEndPush a V₀) m.symm).trans mark,np⟩

#print axioms originalZeroCartanActualFreeSplitReadsSameMark81
#print axioms originalZeroCartanActualGammaNonprojectiveWithFreeRankOne81
end HigherReconstruction.D5ActualAffine.NativeD5WholeCentralSameOriginalUnits
end
