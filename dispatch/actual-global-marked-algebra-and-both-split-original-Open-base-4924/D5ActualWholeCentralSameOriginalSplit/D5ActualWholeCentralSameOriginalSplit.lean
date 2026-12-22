import D5ActualWholeCentralSameOriginalEndAlgebra
import D5ActualPulledOriginalMarkGlobalSplit

/-! Both whole-central pullback paths give an actual split O
summand of their respective bundles, with the same original e₀
under the checked global End algebra isomorphism. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeD5WholeCentralSameOriginalUnits
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HROriginalKMIndependentOldRawAtlas HROriginalPublishedCentralCut
open HROriginalPublishedIndependentCompleted HROriginalPublishedIndependentArc
universe u
variable {K : Type u} [Field K] [CharZero K] {c i : K} {hi : i ^ 2 = -1}
variable {U : (independentOldRawScheme K).Modules}
variable {U₀ : (independentOldZeroCartanScheme K).Modules}
variable {T : (publishedIndependentCompleted K c i hi).Modules}
variable {V₀ Vt : (publishedCompletedCentralSurface K c i hi).Modules}

theorem actualCentralEndAlgEquiv_has_same_original_O_splits
    (P : NativeD5WholeCentralSameOriginalUnits K c i hi
      (U := U) (U₀ := U₀) (T := T) (V₀ := V₀) (Vt := Vt))
    (f₀ : ∀ a, NativeActualTPointwiseSplit V₀ (nativeD5PublishedCentralOrderedAtlas K c i hi a))
    (ft : ∀ a, NativeActualTPointwiseSplit Vt (nativeD5PublishedCentralOrderedAtlas K c i hi a))
    (j : nativeStructureModule (independentOldRawScheme K) ⟶ U)
    (p : U ⟶ nativeStructureModule (independentOldRawScheme K))
    (split : j ≫ p = 𝟙 (nativeStructureModule (independentOldRawScheme K))) :
    let X' := publishedCompletedCentralSurface K c i hi
    let j₀ := (nativeD5WholeCentralUnitViaOriginalZero K c i hi P.oldZero P.zeroToCentral).pulledUnitInclusion j
    let jt := (nativeD5WholeCentralUnitViaLiteralTime K c i hi P.oldToCompleted P.completedToCentral).pulledUnitInclusion j
    ∃ (p₀ : V₀ ⟶ nativeStructureModule X') (pt : Vt ⟶ nativeStructureModule X'),
      j₀ ≫ p₀ = 𝟙 (nativeStructureModule X') ∧ jt ≫ pt = 𝟙 (nativeStructureModule X') ∧
      P.actualCentralEndAlgEquiv f₀ ft (p₀ ≫ j₀) = pt ≫ jt := by
  let L := nativeD5PublishedCentralOrderedAtlas K c i hi
  let X' := publishedCompletedCentralSurface K c i hi
  let a (s : Intersection 6 0) : Fin 6 := (Finset.card_eq_one.mp s.property).choose
  have hslot (s : Intersection 6 0) : s = nativeActualCechZeroSlot (a s) :=
    Subtype.ext (Finset.card_eq_one.mp s.property).choose_spec
  let R (s : Intersection 6 0) := nativeD5PublishedCentralChartObject K c i hi (a s)
  let κ (s : Intersection 6 0) : Spec (R s) ⟶ X' := nativeD5PublishedCentralChartIncl K c i hi (a s)
  letI : ∀ s, IsOpenImmersion (κ s) := fun s => nativeD5PublishedCentralChartIncl_open K c i hi (a s)
  have realOpen (s : Intersection 6 0) : nativeActualCechZeroOpen L s = (κ s).opensRange :=
    (congrArg (nativeActualCechZeroOpen L) (hslot s)).trans (nativeActualCechZeroOpen_mk L (a s))
  let η₀ := nativeD5WholeCentralUnitViaOriginalZero K c i hi P.oldZero P.zeroToCentral
  let ηt := nativeD5WholeCentralUnitViaLiteralTime K c i hi P.oldToCompleted P.completedToCentral
  let b := nativeD5PublishedCentralGamma K c i hi
  let cover := nativeD5PublishedCentralOrderedAtlas_cover K c i hi
  let Q₀ := nativeD5PublishedCentralCechFaces K c i hi V₀ f₀
  let Qt := nativeD5PublishedCentralCechFaces K c i hi Vt ft
  let O₀ := nativeD5PublishedCentralCechZeroOverlap K c i hi V₀ f₀
  let Ot := nativeD5PublishedCentralCechZeroOverlap K c i hi Vt ft
  obtain ⟨p₀, s₀, m₀⟩ := actualPulledOriginalMark_has_global_split η₀ P.asCechComparison.same
    P.asCechComparison.first Q₀ b cover O₀ κ realOpen (fun s => f₀ (a s)) j p split
  obtain ⟨pt, st, mt⟩ := actualPulledOriginalMark_has_global_split ηt P.asCechComparison.same
    P.asCechComparison.second Qt b cover Ot κ realOpen (fun s => ft (a s)) j p split
  refine ⟨p₀, pt, s₀, st, ?_⟩
  change P.actualCentralEndAlgEquiv f₀ ft (p₀ ≫ η₀.pulledUnitInclusion j) = pt ≫ ηt.pulledUnitInclusion j
  exact (congrArg (P.actualCentralEndAlgEquiv f₀ ft) m₀).trans
    ((P.actualCentralEndAlgEquiv_preserves_original_mark f₀ ft j p).trans mt.symm)

#print axioms actualCentralEndAlgEquiv_has_same_original_O_splits
end HigherReconstruction.D5ActualAffine.NativeD5WholeCentralSameOriginalUnits
end
