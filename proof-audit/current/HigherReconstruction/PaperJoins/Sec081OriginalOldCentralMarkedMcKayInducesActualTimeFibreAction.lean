import HigherReconstruction.PaperJoins.Sec081ActualCentralGammaOppositeMarkedMcKayIsDual
import D5ActualWholeCentralSameOriginalSplit
import D5ActualWholeCentralReadsAllOldEnd

/-! Start with the opposite marked McKay presentation *on the zero-Cartan
path only*. On the literal-t pullback of the same old bundle we produce its
own Γ-module and action, including every original Kar endomorphism. No
isomorphism on Γ along these two paths is a hypothesis. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeD5WholeCentralSameOriginalUnits
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HROriginalKMIndependentOldRawAtlas HROriginalPublishedCentralCut
open HROriginalPublishedIndependentCompleted HROriginalPublishedIndependentArc
open HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.GeometryMap.Reduction
universe u
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6500
variable {K : Type u} [Field K] [CharZero K] {c i : K} {hi : i ^ 2 = -1}
variable {U : (independentOldRawScheme K).Modules} {U₀ : (independentOldZeroCartanScheme K).Modules}
variable {T : (publishedIndependentCompleted K c i hi).Modules}
variable {V₀ Vt : (publishedCompletedCentralSurface K c i hi).Modules}

theorem originalLiteralTimeGammaAndAllOldKarActionsFromZeroMarkedMcKay81
    (P : NativeD5WholeCentralSameOriginalUnits K c i hi
      (U := U) (U₀ := U₀) (T := T) (V₀ := V₀) (Vt := Vt))
    (f₀ : ∀ a, NativeActualTPointwiseSplit V₀ (nativeD5PublishedCentralOrderedAtlas K c i hi a))
    (ft : ∀ a, NativeActualTPointwiseSplit Vt (nativeD5PublishedCentralOrderedAtlas K c i hi a))
    (j : nativeStructureModule (independentOldRawScheme K) ⟶ U)
    (p : U ⟶ nativeStructureModule (independentOldRawScheme K)) (split : j ≫ p = 𝟙 _)
    {N : Type u} [AddCommGroup N] [Module (centralRing K) N] [Module.IsReflexive (centralRing K) N]
    (l : N →ₗ[centralRing K] centralRing K) (v : N) (lv : l v = 1)
    (φ : letI := nativeActualGlobalEndBaseAlgebra (nativeD5PublishedCentralGamma K c i hi) V₀;
      End V₀ ≃ₐ[centralRing K] (Module.End (centralRing K) N)ᵐᵒᵖ)
    (free : φ (P.actualCentralOrigZeroMark f₀ j p) = MulOpposite.op (originalMarkedRankOneOp81 l v)) :
    let b := nativeD5PublishedCentralGamma K c i hi
    letI := nativeActualGlobalSectionBaseModule b Vt
    let jt := (nativeD5WholeCentralUnitViaLiteralTime K c i hi P.oldToCompleted P.completedToCentral).pulledUnitInclusion j
    ∃ E : NativeActualGlobalSections Vt ≃ₗ[centralRing K] Module.Dual (centralRing K) N,
      E (originalFreeUnitVector81 jt) = l ∧
      (∀ (g : End U) (x : NativeActualGlobalSections Vt) (n : N),
        E (nativeActualGlobalEndPush b Vt (P.actualCentralTimeEndHom ft g) x) n =
          (E x) ((φ (P.actualCentralOrigZeroEndHom f₀ g)).unop n)) ∧
      Function.Bijective (nativeActualGlobalEndPush b Vt) := by
  let L := nativeD5PublishedCentralOrderedAtlas K c i hi
  let X' := publishedCompletedCentralSurface K c i hi
  let b := nativeD5PublishedCentralGamma K c i hi
  letI := nativeActualGlobalEndBaseAlgebra b V₀
  letI := nativeActualGlobalEndBaseAlgebra b Vt
  letI := nativeActualGlobalSectionBaseModule b Vt
  let a (s : Intersection 6 0) : Fin 6 := (Finset.card_eq_one.mp s.property).choose
  have sing (s : Intersection 6 0) : s = nativeActualCechZeroSlot (a s) :=
    Subtype.ext (Finset.card_eq_one.mp s.property).choose_spec
  let R (s : Intersection 6 0) := nativeD5PublishedCentralChartObject K c i hi (a s)
  let κ (s : Intersection 6 0) : Spec (R s) ⟶ X' := nativeD5PublishedCentralChartIncl K c i hi (a s)
  letI : ∀ s, IsOpenImmersion (κ s) := fun s => nativeD5PublishedCentralChartIncl_open K c i hi (a s)
  have ropen (s : Intersection 6 0) : nativeActualCechZeroOpen L s = (κ s).opensRange :=
    (congrArg (nativeActualCechZeroOpen L) (sing s)).trans (nativeActualCechZeroOpen_mk L (a s))
  let η := nativeD5WholeCentralUnitViaLiteralTime K c i hi P.oldToCompleted P.completedToCentral
  obtain ⟨pt,st,mt⟩ := actualPulledOriginalMark_has_global_split η P.asCechComparison.same
    P.asCechComparison.second (nativeD5PublishedCentralCechFaces K c i hi Vt ft) b
    (nativeD5PublishedCentralOrderedAtlas_cover K c i hi) (nativeD5PublishedCentralCechZeroOverlap K c i hi Vt ft)
    κ ropen (fun s => ft (a s)) j p split
  let A := P.actualCentralEndAlgEquiv f₀ ft
  let ψ := A.symm.trans φ
  have mt' : End.of (pt ≫ η.pulledUnitInclusion j) = P.actualCentralTimeMark ft j p := mt
  have h : ψ (End.of (pt ≫ η.pulledUnitInclusion j)) = MulOpposite.op (originalMarkedRankOneOp81 l v) := calc
    _ = φ (A.symm (P.actualCentralTimeMark ft j p)) := congrArg ψ mt'
    _ = φ (P.actualCentralOrigZeroMark f₀ j p) := congrArg φ
      ((congrArg A.symm (P.actualCentralEndAlgEquiv_preserves_original_mark f₀ ft j p).symm).trans
        (A.symm_apply_apply _))
    _ = _ := free
  obtain ⟨e,ev,eqv,bq⟩ := originalCentralGammaForOppositeMarkedMcKay81 b pt (η.pulledUnitInclusion j)
    st l v lv ψ h
  refine ⟨e,ev,?_,bq⟩
  intro g x n
  have old : ψ (P.actualCentralTimeEndHom ft g) = φ (P.actualCentralOrigZeroEndHom f₀ g) := congrArg φ
    ((congrArg A.symm (P.actualCentralEndAlgEquiv_reads_all_oldEnd f₀ ft g).symm).trans (A.symm_apply_apply _))
  exact (eqv (P.actualCentralTimeEndHom ft g) x n).trans
    (congrArg (fun z : (Module.End (centralRing K) N)ᵐᵒᵖ => (e x) (z.unop n)) old)

#print axioms originalLiteralTimeGammaAndAllOldKarActionsFromZeroMarkedMcKay81
end HigherReconstruction.D5ActualAffine.NativeD5WholeCentralSameOriginalUnits
end
