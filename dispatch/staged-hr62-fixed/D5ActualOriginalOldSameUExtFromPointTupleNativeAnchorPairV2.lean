import D5ActualOriginalOldSameUExtFromPointTupleKernelCokernel
import D5ActualOriginalSameUExtAnchorInclusionRetract
import D5ActualOriginalSameUExtAnchoredQuotientSections
import D5ActualModuleSelfExtensionKernelSections
import Mathlib.Tactic.Abel

/-! The source of the actual old reflection, on a true native
anchor. The first coordinate is the already checked retraction of
the original inclusion; the second is exactly its quotient. Their
pair is bijective by the original kernel and local quotient lift,
without choosing a splitting of the global extension. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas
universe u
variable (K : Type u) [Field K] [CharZero K] (U : (independentOldRawScheme K).Modules)

abbrev nativeD5OriginalOldSameUExt_nativeFromPointTuple
    (c : NativeD5OriginalEndCechAllTupleSlots K (nativeD5OriginalOldSameUPointBundle K U) 1)
    (hc : nativeD5OriginalEndCechAllTupleDifferential K (nativeD5OriginalOldSameUPointBundle K U) 1 c = 0) :
    NativeActualModuleSelfExtension (nativeD5OriginalOldSameUPointBundle K U) :=
  nativeD5OriginalSameUExtOrdinaryExactSequence K (nativeD5OriginalOldSameUPointBundle K U)
    (nativeD5OriginalCechAllTupleModuleToFiniteSlots K (nativeD5OriginalOldSameUPointEnd K U) 1 c)
    (nativeD5OriginalOldSameUEnd_pointTupleFiniteProjection_closed K U c hc)

variable (c : NativeD5OriginalEndCechAllTupleSlots K (nativeD5OriginalOldSameUPointBundle K U) 1)
variable (hc : nativeD5OriginalEndCechAllTupleDifferential K (nativeD5OriginalOldSameUPointBundle K U) 1 c = 0)
variable (V : (literalSixChartScheme K).Opens) (a : Fin 6) (hV : V ≤ nativeD5OriginalSixOrderedAtlas K a)

def nativeD5OriginalOldSameUExt_nativeFromPointTuple_anchorPairMap :
    let S := nativeD5OriginalOldSameUExt_nativeFromPointTuple K U c hc
    chartSections V S.middle →ₗ[chartRing V] (chartSections V (nativeD5OriginalOldSameUPointBundle K U) × chartSections V (nativeD5OriginalOldSameUPointBundle K U)) :=
  let z := nativeD5OriginalCechAllTupleModuleToFiniteSlots K (nativeD5OriginalOldSameUPointEnd K U) 1 c
  let S := nativeD5OriginalOldSameUExt_nativeFromPointTuple K U c hc
  (nativeD5OriginalSameUExtAnchorInclusionRetract K (nativeD5OriginalOldSameUPointBundle K U) z V a hV).prod
    (S.quotient.val.app (op V)).hom

theorem nativeD5OriginalOldSameUExt_nativeFromPointTuple_anchorPair_bijective :
    Function.Bijective (nativeD5OriginalOldSameUExt_nativeFromPointTuple_anchorPairMap K U c hc V a hV) := by
  let T := nativeD5OriginalOldSameUPointBundle K U
  let z := nativeD5OriginalCechAllTupleModuleToFiniteSlots K (nativeD5OriginalOldSameUPointEnd K U) 1 c
  let h := nativeD5OriginalOldSameUEnd_pointTupleFiniteProjection_closed K U c hc
  let S := nativeD5OriginalOldSameUExt_nativeFromPointTuple K U c hc
  let i : chartSections V T →ₗ[chartRing V] chartSections V S.middle :=
    (S.inclusion.val.app (op V)).hom
  let q : chartSections V S.middle →ₗ[chartRing V] chartSections V T :=
    (S.quotient.val.app (op V)).hom
  let r : chartSections V S.middle →ₗ[chartRing V] chartSections V T :=
    nativeD5OriginalSameUExtAnchorInclusionRetract K T z V a hV
  have interior (w : chartSections V T) : r (i w) = w :=
    nativeD5OriginalSameUExtAnchorInclusionRetract_inclusion K T z V a hV w
  have ker (w : chartSections V S.middle) : q w = 0 ↔ ∃ v : chartSections V T, i v = w :=
    NativeActualModuleSelfExtension.section_kernel_iff S (op V) w
  have zero (w : chartSections V T) : q (i w) = 0 := (ker (i w)).mpr ⟨w, rfl⟩
  have onto : Function.Surjective q :=
    nativeD5OriginalSameUExtQuotient_anchored_sectionSurjective K T z h V a hV
  change Function.Bijective (r.prod q)
  constructor
  · intro x y hh
    have h₁ : r x = r y := congrArg Prod.fst hh
    have h₂ : q x = q y := congrArg Prod.snd hh
    have hz : q (x - y) = 0 := by rw [map_sub, h₂, sub_self]
    obtain ⟨w, hw⟩ := (ker (x - y)).mp hz
    have h₀ : w = 0 := by
      calc
        _ = r (i w) := (interior w).symm
        _ = r (x - y) := congrArg (fun v : chartSections V S.middle => r v) hw
        _ = 0 := by rw [map_sub, h₁, sub_self]
    exact sub_eq_zero.mp (hw.symm.trans ((congrArg (fun v : chartSections V T => i v) h₀).trans (map_zero i)))
  · intro p
    obtain ⟨w, hw⟩ := onto p.2
    refine ⟨w + i (p.1 - r w), Prod.ext ?_ ?_⟩
    · change r (w + i (p.1 - r w)) = p.1
      rw [map_add, interior]
      abel
    · change q (w + i (p.1 - r w)) = p.2
      rw [map_add, zero, add_zero, hw]

def nativeD5OriginalOldSameUExt_nativeFromPointTuple_anchorPairEquiv :
    let S := nativeD5OriginalOldSameUExt_nativeFromPointTuple K U c hc
    chartSections V S.middle ≃ₗ[chartRing V] (chartSections V (nativeD5OriginalOldSameUPointBundle K U) × chartSections V (nativeD5OriginalOldSameUPointBundle K U)) :=
  LinearEquiv.ofBijective (nativeD5OriginalOldSameUExt_nativeFromPointTuple_anchorPairMap K U c hc V a hV)
    (nativeD5OriginalOldSameUExt_nativeFromPointTuple_anchorPair_bijective K U c hc V a hV)

#print axioms nativeD5OriginalOldSameUExt_nativeFromPointTuple_anchorPairMap
#print axioms nativeD5OriginalOldSameUExt_nativeFromPointTuple_anchorPair_bijective
#print axioms nativeD5OriginalOldSameUExt_nativeFromPointTuple_anchorPairEquiv
end HigherReconstruction.D5ActualAffine
end
