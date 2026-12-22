import HROriginalKMPublishedCompletedAmbientLocalTests
import HROriginalKMMarkedP1TestConverse

/-! Uniqueness of extension to the actual completed ambient over
an injective local ring test. The two possible frames are compared by
the actual P¹ scheme pullbacks and the five-factor universal property. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbient
open HROriginalKMMarkedP1 HROriginalKMPrincipalRingScheme HROriginalKMAffineSpecRead
open HROriginalRawAmbientFiveFactor HROriginalRawAmbientFiveFlip HROriginalKMRawAllExactPullbacks
open HROriginalKMOriginalRawGraphIntoAmbient
open GenericDoubleRoot Weyl Singular
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)
variable {V F : Type u} [CommRing V] [IsLocalRing V] [CommRing F]

theorem originalCompletedAmbient_localTest_unique
    (ρ : V →+* F) (hinj : Function.Injective ρ)
    {f g : Spec (CommRingCat.of V) ⟶ completedOriginalAmbient K c i hi}
    (hbase : f ≫ completedOriginalAmbientToBase K c i hi =
      g ≫ completedOriginalAmbientToBase K c i hi)
    (hgen : exactSpecMap ρ ≫ f = exactSpecMap ρ ≫ g) : f = g := by
  obtain ⟨a, p, x, hp⟩ := originalCompletedAmbient_hasFrame K c i hi f
  obtain ⟨b, q, y, hq⟩ := originalCompletedAmbient_hasFrame K c i hi g
  have hb : exactSpecMap p = exactSpecMap q := by
    rw [← originalCompletedAmbientFramePoint_base K c i hi a p x, hp,
      ← originalCompletedAmbientFramePoint_base K c i hi b q y, hq, hbase]
  have hpq : p = q := congrArg (fun k : CommRingCat.of (Local.BaseRing c) ⟶ CommRingCat.of V => k.hom)
    (nativeSpecMap_injective hb)
  subst q
  have he : originalCompletedAmbientFramePoint K c i hi a (ρ.comp p) (fun j => ρ (x j)) =
      originalCompletedAmbientFramePoint K c i hi b (ρ.comp p) (fun j => ρ (y j)) := by
    rw [← originalCompletedAmbientFramePoint_restrict, ← originalCompletedAmbientFramePoint_restrict,
      hp, hq, hgen]
  have hcoord (j : P1Slot) :
      lineTestChart (ρ.comp p) (ρ (x j)) ≫
          lineInclude (Local.BaseRing c) (frameMarks (asOriginalRawProjectiveFrame a) j) =
        lineTestChart (ρ.comp p) (ρ (y j)) ≫
          lineInclude (Local.BaseRing c) (frameMarks (asOriginalRawProjectiveFrame b) j) := by
    have h := congrArg (fun t : Spec (CommRingCat.of F) ⟶ completedOriginalAmbient K c i hi =>
      t ≫ completedAmbientStandardFactor K c i hi j) he
    simpa only [originalCompletedAmbientFramePoint_factor] using h
  rw [← hp, ← hq]
  apply originalCompletedAmbientFramePoint_eq
  · intro j hs
    apply hinj
    have h := hcoord j
    rw [← hs] at h
    exact lineTestChart_sameMark_coordinate (ρ.comp p) (ρ (x j)) (ρ (y j)) _ h
  · intro j hd
    apply hinj
    rw [map_mul, map_one]
    exact lineTestChart_differentMark_coordinate (ρ.comp p) (ρ (x j)) (ρ (y j)) _ _ hd (hcoord j)

#print axioms originalCompletedAmbient_localTest_unique
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbient
