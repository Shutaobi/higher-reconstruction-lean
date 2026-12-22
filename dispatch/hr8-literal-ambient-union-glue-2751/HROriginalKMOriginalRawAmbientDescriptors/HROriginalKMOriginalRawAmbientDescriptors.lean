import HROriginalKMOriginalRawAmbientUnion
import D5GeoKMUniversalOriginalRawMixedFrameParityCocycle

/-! Exact pair and triple declarations for the original 2×16 raw
ambient atlas.  Both Boolean first reciprocal flag and residual
slots are intrinsic to the original ordered frames.  Cyclically
permuting three frames leaves the *exact* inverted list unchanged. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMOriginalRawAmbientDescriptors

open UniversalResidual HROriginalKMOriginalRawAmbientRefinement HROriginalKMOriginalRawAmbientOpenRanges
open HROriginalKMOriginalRawAmbientUnion
universe u
variable (K : Type u) [Field K]

abbrev RawAmbientDescriptor := Bool × Finset (Fin 4)

def originalRawAmbientPairDescriptor (a b : RawOriginalProjectiveFrame) : RawAmbientDescriptor :=
  ⟨decide (a.firstV ≠ b.firstV), originalVFrameDiff a.residual b.residual⟩

def originalRawAmbientTripleDescriptor (a b c : RawOriginalProjectiveFrame) : RawAmbientDescriptor :=
  let p := originalRawAmbientPairDescriptor a b
  let q := originalRawAmbientPairDescriptor a c
  ⟨p.1 || q.1, p.2 ∪ q.2⟩

theorem originalRawAmbientPairDescriptor_symm (a b : RawOriginalProjectiveFrame) :
    originalRawAmbientPairDescriptor a b = originalRawAmbientPairDescriptor b a := by
  apply Prod.ext
  · change decide (a.firstV ≠ b.firstV) = decide (b.firstV ≠ a.firstV)
    by_cases hab : a.firstV = b.firstV
    · simp [hab]
    · simp [hab, Ne.symm hab]
  · change originalVFrameDiff a.residual b.residual = originalVFrameDiff b.residual a.residual
    ext j
    simp only [originalVFrameDiff_mem, ne_comm]

private theorem rawTripleFirst_cycle :
    ∀ a b c : Bool, (decide (a ≠ b) || decide (a ≠ c)) = (decide (b ≠ c) || decide (b ≠ a)) := by
  decide

theorem originalRawAmbientTripleDescriptor_cycle (a b c : RawOriginalProjectiveFrame) :
    originalRawAmbientTripleDescriptor a b c = originalRawAmbientTripleDescriptor b c a := by
  apply Prod.ext
  · exact rawTripleFirst_cycle a.firstV b.firstV c.firstV
  · change originalVFrameDiff a.residual b.residual ∪ originalVFrameDiff a.residual c.residual =
      originalVFrameDiff b.residual c.residual ∪ originalVFrameDiff b.residual a.residual
    ext j
    simp only [Finset.mem_union, originalVFrameDiff_mem]
    cases ha : a.residual j <;> cases hb : b.residual j <;> cases hc : c.residual j <;> simp [ha, hb, hc]

theorem originalRawAmbientPairDescriptor_flipFirst (a b : RawOriginalProjectiveFrame) :
    b.firstV ≠ a.firstV → (originalRawAmbientPairDescriptor a b).1 = true := by
  intro h
  change decide (a.firstV ≠ b.firstV) = true
  simp [Ne.symm h]

theorem originalRawAmbientPairDescriptor_reverseSlots (a b : RawOriginalProjectiveFrame) :
    originalVFrameDiff b.residual a.residual ⊆ (originalRawAmbientPairDescriptor a b).2 := by
  change (originalRawAmbientPairDescriptor b a).2 ⊆ (originalRawAmbientPairDescriptor a b).2
  rw [originalRawAmbientPairDescriptor_symm b a]

abbrev rawAmbientDescriptorSpec (p : RawAmbientDescriptor) : Scheme.{u} :=
  rawAmbientExactSpec K p.2 p.1

def rawAmbientDescriptorIncl (p : RawAmbientDescriptor) : rawAmbientDescriptorSpec K p ⟶ rawAmbientAffineSpec K :=
  rawAmbientExactIncl K p.2 p.1

def rawAmbientDescriptorRefine (p q : RawAmbientDescriptor) (h : p.2 ⊆ q.2) (he : p.1 = true → q.1 = true) :
    rawAmbientDescriptorSpec K q ⟶ rawAmbientDescriptorSpec K p :=
  rawAmbientExactRefine K p.2 q.2 h p.1 q.1 he

def originalRawAmbientPairIncl (a b : RawOriginalProjectiveFrame) :
    rawAmbientDescriptorSpec K (originalRawAmbientPairDescriptor a b) ⟶ rawAmbientAffineSpec K :=
  rawAmbientDescriptorIncl K (originalRawAmbientPairDescriptor a b)

theorem originalRawAmbientPairIncl_open (a b : RawOriginalProjectiveFrame) :
    IsOpenImmersion (originalRawAmbientPairIncl K a b) :=
  rawAmbientExactIncl_open K _ _

def originalRawAmbientTripleLeft (a b c : RawOriginalProjectiveFrame) :
    rawAmbientDescriptorSpec K (originalRawAmbientTripleDescriptor a b c) ⟶
      rawAmbientDescriptorSpec K (originalRawAmbientPairDescriptor a b) :=
  rawAmbientDescriptorRefine K _ _ Finset.subset_union_left (rawAmbientUnion_firstLeft _ _)

def originalRawAmbientTripleRight (a b c : RawOriginalProjectiveFrame) :
    rawAmbientDescriptorSpec K (originalRawAmbientTripleDescriptor a b c) ⟶
      rawAmbientDescriptorSpec K (originalRawAmbientPairDescriptor a c) :=
  rawAmbientDescriptorRefine K _ _ Finset.subset_union_right (rawAmbientUnion_firstRight _ _)

theorem originalRawAmbientTriple_isPullback (a b c : RawOriginalProjectiveFrame) :
    IsPullback (originalRawAmbientTripleLeft K a b c) (originalRawAmbientTripleRight K a b c)
      (originalRawAmbientPairIncl K a b) (originalRawAmbientPairIncl K a c) :=
  rawAmbientUnion_pullback K _ _ _ _

#print axioms originalRawAmbientPairDescriptor_symm
#print axioms originalRawAmbientTripleDescriptor_cycle
#print axioms originalRawAmbientPairDescriptor_flipFirst
#print axioms originalRawAmbientPairDescriptor_reverseSlots
#print axioms originalRawAmbientPairIncl_open
#print axioms originalRawAmbientTriple_isPullback

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMOriginalRawAmbientDescriptors
