import HROriginalKMOriginalRawAmbientCycle
import Mathlib.AlgebraicGeometry.Gluing

/-! Native Scheme gluing of the original raw before-wire 2×16
projective ambient: each pair uses precisely the changed coordinates,
its triple uses their union, and both quotient-independent switches
are the original coordinate inversions.  This construction does not
choose charts from the six-cover of the graph. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMOriginalRawAmbientGlue

open W4Universal UniversalResidual RawProjectiveMixedSwitch
open HROriginalKMOriginalRawAmbientOpenRanges HROriginalKMOriginalRawAmbientRefinement
open HROriginalKMOriginalRawAmbientDescriptors HROriginalKMOriginalRawAmbientCycle
universe u
variable (K : Type u) [Field K]

local instance rawProjectiveGlueWholeRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)

private theorem pair_self_descriptor (a : RawOriginalProjectiveFrame) :
    originalRawAmbientPairDescriptor a a = (false, ∅) := by
  apply Prod.ext
  · change decide (a.firstV ≠ a.firstV) = false
    simp
  · change originalVFrameDiff a.residual a.residual = ∅
    ext j
    simp [originalVFrameDiff_mem]

theorem originalRawAmbientPairIncl_diag_iso (a : RawOriginalProjectiveFrame) : IsIso (originalRawAmbientPairIncl K a a) := by
  change IsIso (rawAmbientDescriptorIncl K (originalRawAmbientPairDescriptor a a))
  rw [pair_self_descriptor]
  change IsIso (rawAmbientResidualFst K ∅)
  letI := rawAmbientResidualFst_open K ∅
  let i : rawAmbientAffineSpec K ⟶ rawAmbientAffineSpec K := 𝟙 _
  letI : IsOpenImmersion i := by
    change IsOpenImmersion (𝟙 (rawAmbientAffineSpec K))
    infer_instance
  have h : Set.range (rawAmbientResidualFst K ∅).base = Set.range i.base := by
    rw [rawAmbientResidualFst_range]
    have h₁ : denominator (FirstUProduct K) ∅ = 1 := Finset.prod_empty
    rw [h₁]
    change ((PrimeSpectrum.basicOpen (1 : FirstOriginalReciprocalRawFour K)) :
      Set (PrimeSpectrum (FirstOriginalReciprocalRawFour K))) = Set.range id
    simp
  let e := IsOpenImmersion.isoOfRangeEq (rawAmbientResidualFst K ∅) i h
  have he : e.hom = rawAmbientResidualFst K ∅ := by
    have hf : e.hom ≫ i = rawAmbientResidualFst K ∅ :=
      IsOpenImmersion.isoOfRangeEq_hom_fac (rawAmbientResidualFst K ∅) i h
    change e.hom ≫ 𝟙 (rawAmbientAffineSpec K) = rawAmbientResidualFst K ∅ at hf
    rwa [Category.comp_id] at hf
  rw [← he]
  infer_instance

attribute [local instance] originalRawAmbientPairIncl_open

def originalRawAmbientTripleIso (a b c : RawOriginalProjectiveFrame) :
    rawAmbientDescriptorSpec K (originalRawAmbientTripleDescriptor a b c) ≅
      pullback (originalRawAmbientPairIncl K a b) (originalRawAmbientPairIncl K a c) :=
  (originalRawAmbientTriple_isPullback K a b c).isoPullback

theorem originalRawAmbientTripleIso_fst (a b c : RawOriginalProjectiveFrame) :
    (originalRawAmbientTripleIso K a b c).hom ≫
      pullback.fst (originalRawAmbientPairIncl K a b) (originalRawAmbientPairIncl K a c) =
        originalRawAmbientTripleLeft K a b c :=
  (originalRawAmbientTriple_isPullback K a b c).isoPullback_hom_fst

theorem originalRawAmbientTripleIso_snd (a b c : RawOriginalProjectiveFrame) :
    (originalRawAmbientTripleIso K a b c).hom ≫
      pullback.snd (originalRawAmbientPairIncl K a b) (originalRawAmbientPairIncl K a c) =
        originalRawAmbientTripleRight K a b c :=
  (originalRawAmbientTriple_isPullback K a b c).isoPullback_hom_snd

def originalRawAmbientNativeCycle (a b c : RawOriginalProjectiveFrame) :
    pullback (originalRawAmbientPairIncl K a b) (originalRawAmbientPairIncl K a c) ⟶
      pullback (originalRawAmbientPairIncl K b c) (originalRawAmbientPairIncl K b a) :=
  (originalRawAmbientTripleIso K a b c).inv ≫ originalRawAmbientTripleSwitch K a b c ≫
    (originalRawAmbientTripleIso K b c a).hom

theorem originalRawAmbientNativeCycle_fac (a b c : RawOriginalProjectiveFrame) :
    originalRawAmbientNativeCycle K a b c ≫
      pullback.snd (originalRawAmbientPairIncl K b c) (originalRawAmbientPairIncl K b a) =
        pullback.fst (originalRawAmbientPairIncl K a b) (originalRawAmbientPairIncl K a c) ≫
          originalRawAmbientPairSwitch K a b := by
  calc
    _ = (originalRawAmbientTripleIso K a b c).inv ≫ originalRawAmbientTripleSwitch K a b c ≫
        originalRawAmbientTripleRight K b c a := by
      simp only [originalRawAmbientNativeCycle, Category.assoc, originalRawAmbientTripleIso_snd]
    _ = (originalRawAmbientTripleIso K a b c).inv ≫ originalRawAmbientTripleLeft K a b c ≫
        originalRawAmbientPairSwitch K a b :=
      congrArg (fun m => (originalRawAmbientTripleIso K a b c).inv ≫ m)
        (originalRawAmbientTripleSwitch_fac K a b c)
    _ = _ := by
      rw [← originalRawAmbientTripleIso_fst K a b c]
      simp

theorem originalRawAmbientNativeCycle_cocycle (a b c : RawOriginalProjectiveFrame) :
    originalRawAmbientNativeCycle K a b c ≫ originalRawAmbientNativeCycle K b c a ≫
      originalRawAmbientNativeCycle K c a b = 𝟙 _ := by
  calc
    _ = (originalRawAmbientTripleIso K a b c).inv ≫
        (originalRawAmbientTripleSwitch K a b c ≫ originalRawAmbientTripleSwitch K b c a ≫
          originalRawAmbientTripleSwitch K c a b) ≫ (originalRawAmbientTripleIso K a b c).hom := by
      simp only [originalRawAmbientNativeCycle, Category.assoc, Iso.hom_inv_id_assoc]
    _ = _ := by rw [originalRawAmbientTripleSwitch_cocycle]; simp

def literalOriginalRawAmbientGlueData : Scheme.GlueData.{u} where
  toGlueData :=
    { J := ULift.{u} RawOriginalProjectiveFrame
      U := fun _ => rawAmbientAffineSpec K
      V := fun a => rawAmbientDescriptorSpec K (originalRawAmbientPairDescriptor a.1.down a.2.down)
      f := fun a b => originalRawAmbientPairIncl K a.down b.down
      f_mono := fun _ _ => inferInstance
      f_hasPullback := fun _ _ _ => inferInstance
      f_id := fun a => originalRawAmbientPairIncl_diag_iso K a.down
      t := fun a b => originalRawAmbientPairSwitch K a.down b.down
      t_id := fun a => originalRawAmbientPairSwitch_diagonal K a.down
      t' := fun a b c => originalRawAmbientNativeCycle K a.down b.down c.down
      t_fac := fun a b c => originalRawAmbientNativeCycle_fac K a.down b.down c.down
      cocycle := fun a b c => originalRawAmbientNativeCycle_cocycle K a.down b.down c.down }
  f_open := fun a b => originalRawAmbientPairIncl_open K a.down b.down

abbrev literalOriginalRawAmbient : Scheme.{u} := (literalOriginalRawAmbientGlueData K).glued

def literalOriginalRawAmbientIncl (a : RawOriginalProjectiveFrame) :
    rawAmbientAffineSpec K ⟶ literalOriginalRawAmbient K :=
  (literalOriginalRawAmbientGlueData K).ι (ULift.up a)

theorem literalOriginalRawAmbientIncl_open (a : RawOriginalProjectiveFrame) :
    IsOpenImmersion (literalOriginalRawAmbientIncl K a) :=
  (literalOriginalRawAmbientGlueData K).ι_isOpenImmersion (ULift.up a)

theorem literalOriginalRawAmbientCover (x : literalOriginalRawAmbient K) :
    ∃ (a : RawOriginalProjectiveFrame) (y : rawAmbientAffineSpec K), (literalOriginalRawAmbientIncl K a).base y = x := by
  obtain ⟨a, y, h⟩ := (literalOriginalRawAmbientGlueData K).ι_jointly_surjective x
  exact ⟨a.down, y, h⟩

theorem literalOriginalRawAmbientPairPullback (a b : RawOriginalProjectiveFrame) :
    IsPullback (originalRawAmbientPairIncl K a b) (originalRawAmbientPairSwitch K a b ≫ originalRawAmbientPairIncl K b a)
      (literalOriginalRawAmbientIncl K a) (literalOriginalRawAmbientIncl K b) :=
  ⟨⟨((literalOriginalRawAmbientGlueData K).vPullbackCone (ULift.up a) (ULift.up b)).condition⟩,
    ⟨(literalOriginalRawAmbientGlueData K).vPullbackConeIsLimit (ULift.up a) (ULift.up b)⟩⟩

#print axioms originalRawAmbientPairIncl_diag_iso
#print axioms originalRawAmbientNativeCycle_fac
#print axioms originalRawAmbientNativeCycle_cocycle
#print axioms literalOriginalRawAmbientGlueData
#print axioms literalOriginalRawAmbientIncl_open
#print axioms literalOriginalRawAmbientCover
#print axioms literalOriginalRawAmbientPairPullback

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMOriginalRawAmbientGlue
