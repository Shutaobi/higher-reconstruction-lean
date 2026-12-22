import HROriginalKMPublishedCompletedAmbientProduct
import HROriginalKMMarkedP1StandardBaseIso

/-! At the exact completed contraction target the same completed ambient
is the actual relative product of five standard projective lines over
that ring. The two-chart identifications of the factors preserve both
projection arrows already used to attach the graph. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbient
open HROriginalKMMarkedP1 HROriginalRawAmbientFiveFactor
open GenericDoubleRoot Weyl Singular
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

def completedAmbientStandardFactor (j : P1Slot) :
    completedOriginalAmbient K c i hi ⟶ markedP1 (Local.BaseRing c) :=
  completedAmbientFactor K c i hi j ≫ (markedP1PulledStandardIso (completedAmbientBaseRead K c i hi)).hom

theorem completedAmbientStandardFactor_overBase (j : P1Slot) :
    completedAmbientStandardFactor K c i hi j ≫ lineToBase (Local.BaseRing c) =
      completedOriginalAmbientToBase K c i hi := by
  change (completedAmbientFactor K c i hi j ≫ markedP1PulledToStandard (completedAmbientBaseRead K c i hi)) ≫
    lineToBase (Local.BaseRing c) = _
  rw [Category.assoc, markedP1PulledToStandard_base, completedAmbientFactor_reads_base]

theorem completedOriginalAmbient_is_standardRelativeProduct {W : Scheme.{u}}
    (p : W ⟶ lineBase (Local.BaseRing c)) (f : P1Slot → (W ⟶ markedP1 (Local.BaseRing c)))
    (h : ∀ j, f j ≫ lineToBase (Local.BaseRing c) = p) :
    ∃! l : W ⟶ completedOriginalAmbient K c i hi,
      l ≫ completedOriginalAmbientToBase K c i hi = p ∧ ∀ j, l ≫ completedAmbientStandardFactor K c i hi j = f j := by
  let s := completedAmbientBaseRead K c i hi
  let e := markedP1PulledStandardIso s
  let f' : P1Slot → (W ⟶ markedP1Pulled s) := fun j => f j ≫ e.inv
  have h' (j : P1Slot) : f' j ≫ markedP1PulledToBase s = p := by
    change (f j ≫ markedP1StandardToPulled s) ≫ markedP1PulledToBase s = p
    rw [Category.assoc, markedP1StandardToPulled_base, h j]
  obtain ⟨m, hm, hu⟩ := completedOriginalAmbient_is_relativeProduct K c i hi p f' h'
  refine ⟨m, ⟨hm.1, ?_⟩, ?_⟩
  · intro j
    change m ≫ (completedAmbientFactor K c i hi j ≫ e.hom) = f j
    rw [← Category.assoc, hm.2 j]
    change (f j ≫ e.inv) ≫ e.hom = f j
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · intro l hl
    apply hu l
    refine ⟨hl.1, ?_⟩
    intro j
    have he := congrArg (fun g => g ≫ e.inv) (hl.2 j)
    change (l ≫ (completedAmbientFactor K c i hi j ≫ e.hom)) ≫ e.inv = f' j at he
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using he

#print axioms completedAmbientStandardFactor_overBase
#print axioms completedOriginalAmbient_is_standardRelativeProduct

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbient
