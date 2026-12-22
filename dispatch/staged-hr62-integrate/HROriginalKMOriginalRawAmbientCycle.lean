import HROriginalKMOriginalRawAmbientDescriptors
import HROriginalKMOriginalRawAmbientSwitchRefinement

/-! The cyclic raw ambient transition is the exact marked coordinate
switch transported only across equality of its two localization
descriptors. The compatibility arrow into a pair open and the
return around a triple are identities on these concrete rings. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMOriginalRawAmbientCycle

open UniversalResidual HROriginalKMOriginalRawAmbientDescriptors HROriginalKMOriginalRawAmbientRefinement
open HROriginalKMOriginalRawAmbientExactSwitch HROriginalKMOriginalRawAmbientSwitchRefinement
open HROriginalKMOriginalRawAmbientUnion
universe u
variable (K : Type u) [Field K]

def rawAmbientDescriptorSwitch (a b : RawOriginalProjectiveFrame) (p q : RawAmbientDescriptor) (hp : p = q) :
    rawAmbientDescriptorSpec K p ⟶ rawAmbientDescriptorSpec K q :=
  rawAmbientExactSwitch K a b p.2 p.1 ≫ eqToHom (congrArg (rawAmbientDescriptorSpec K) hp)

theorem rawAmbientDescriptorSwitch_diagonal (a : RawOriginalProjectiveFrame) (p : RawAmbientDescriptor)
    (hp : p = p) : rawAmbientDescriptorSwitch K a a p p hp = 𝟙 _ := by
  have hh : hp = rfl := Subsingleton.elim _ _
  rw [hh]
  simp only [rawAmbientDescriptorSwitch, eqToHom_refl, Category.comp_id, rawAmbientExactSwitch_diagonal]

theorem rawAmbientDescriptorSwitch_comp (a b c : RawOriginalProjectiveFrame) (p q r : RawAmbientDescriptor)
    (hp : p = q) (hq : q = r) (hba : originalVFrameDiff b.residual a.residual ⊆ p.2)
    (hcb : originalVFrameDiff c.residual b.residual ⊆ p.2) :
    rawAmbientDescriptorSwitch K a b p q hp ≫ rawAmbientDescriptorSwitch K b c q r hq =
      rawAmbientDescriptorSwitch K a c p r (hp.trans hq) := by
  subst q
  subst r
  simp only [rawAmbientDescriptorSwitch, eqToHom_refl, Category.comp_id]
  exact rawAmbientExactSwitch_comp K a b c p.2 p.1 hba hcb

theorem rawAmbientDescriptorSwitch_refines (a b : RawOriginalProjectiveFrame)
    (p p' q q' : RawAmbientDescriptor) (hp : p = p') (hq : q = q')
    (h : p.2 ⊆ q.2) (he : p.1 = true → q.1 = true)
    (h' : p'.2 ⊆ q'.2) (he' : p'.1 = true → q'.1 = true)
    (hs : originalVFrameDiff b.residual a.residual ⊆ p.2) (hfirst : b.firstV ≠ a.firstV → p.1 = true) :
    rawAmbientDescriptorSwitch K a b q q' hq ≫ rawAmbientDescriptorRefine K p' q' h' he' =
      rawAmbientDescriptorRefine K p q h he ≫ rawAmbientDescriptorSwitch K a b p p' hp := by
  subst p'
  subst q'
  simp only [rawAmbientDescriptorSwitch, eqToHom_refl, Category.comp_id]
  exact rawAmbientExactSwitch_refines K a b p.2 q.2 h hs p.1 q.1 he hfirst

def originalRawAmbientPairSwitch (a b : RawOriginalProjectiveFrame) :
    rawAmbientDescriptorSpec K (originalRawAmbientPairDescriptor a b) ⟶
      rawAmbientDescriptorSpec K (originalRawAmbientPairDescriptor b a) :=
  rawAmbientDescriptorSwitch K a b _ _ (originalRawAmbientPairDescriptor_symm a b)

theorem originalRawAmbientPairSwitch_diagonal (a : RawOriginalProjectiveFrame) :
    originalRawAmbientPairSwitch K a a = 𝟙 _ :=
  rawAmbientDescriptorSwitch_diagonal K a _ _

def originalRawAmbientTripleSwitch (a b c : RawOriginalProjectiveFrame) :
    rawAmbientDescriptorSpec K (originalRawAmbientTripleDescriptor a b c) ⟶
      rawAmbientDescriptorSpec K (originalRawAmbientTripleDescriptor b c a) :=
  rawAmbientDescriptorSwitch K a b _ _ (originalRawAmbientTripleDescriptor_cycle a b c)

theorem originalRawAmbientTripleSwitch_fac (a b c : RawOriginalProjectiveFrame) :
    originalRawAmbientTripleSwitch K a b c ≫ originalRawAmbientTripleRight K b c a =
      originalRawAmbientTripleLeft K a b c ≫ originalRawAmbientPairSwitch K a b :=
  rawAmbientDescriptorSwitch_refines K a b
    (originalRawAmbientPairDescriptor a b) (originalRawAmbientPairDescriptor b a)
    (originalRawAmbientTripleDescriptor a b c) (originalRawAmbientTripleDescriptor b c a)
    (originalRawAmbientPairDescriptor_symm a b) (originalRawAmbientTripleDescriptor_cycle a b c)
    Finset.subset_union_left (rawAmbientUnion_firstLeft _ _)
    Finset.subset_union_right (rawAmbientUnion_firstRight _ _)
    (originalRawAmbientPairDescriptor_reverseSlots a b) (originalRawAmbientPairDescriptor_flipFirst a b)

theorem originalRawAmbientTripleSwitch_cocycle (a b c : RawOriginalProjectiveFrame) :
    originalRawAmbientTripleSwitch K a b c ≫ originalRawAmbientTripleSwitch K b c a ≫
      originalRawAmbientTripleSwitch K c a b = 𝟙 _ := by
  let p := originalRawAmbientTripleDescriptor a b c
  let q := originalRawAmbientTripleDescriptor b c a
  let r := originalRawAmbientTripleDescriptor c a b
  let hp : p = q := originalRawAmbientTripleDescriptor_cycle a b c
  let hq : q = r := originalRawAmbientTripleDescriptor_cycle b c a
  let hr : r = p := originalRawAmbientTripleDescriptor_cycle c a b
  have hba : originalVFrameDiff b.residual a.residual ⊆ p.2 :=
    (originalRawAmbientPairDescriptor_reverseSlots a b).trans Finset.subset_union_left
  have hca : originalVFrameDiff c.residual a.residual ⊆ p.2 :=
    (originalRawAmbientPairDescriptor_reverseSlots a c).trans Finset.subset_union_right
  have hac : originalVFrameDiff a.residual c.residual ⊆ p.2 := Finset.subset_union_right
  have hcb : originalVFrameDiff c.residual b.residual ⊆ p.2 := by
    rw [hp]
    exact (originalRawAmbientPairDescriptor_reverseSlots b c).trans Finset.subset_union_left
  change rawAmbientDescriptorSwitch K a b p q hp ≫ rawAmbientDescriptorSwitch K b c q r hq ≫
    rawAmbientDescriptorSwitch K c a r p hr = 𝟙 _
  rw [← Category.assoc, rawAmbientDescriptorSwitch_comp K a b c p q r hp hq hba hcb,
    rawAmbientDescriptorSwitch_comp K a c a p r p (hp.trans hq) hr hca hac,
    rawAmbientDescriptorSwitch_diagonal]

#print axioms rawAmbientDescriptorSwitch_diagonal
#print axioms rawAmbientDescriptorSwitch_comp
#print axioms rawAmbientDescriptorSwitch_refines
#print axioms originalRawAmbientPairSwitch_diagonal
#print axioms originalRawAmbientTripleSwitch_fac
#print axioms originalRawAmbientTripleSwitch_cocycle

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMOriginalRawAmbientCycle
