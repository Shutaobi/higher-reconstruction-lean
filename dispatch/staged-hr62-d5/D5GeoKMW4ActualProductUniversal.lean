import D5GeoKMW4AmbientProduct

/-!
Ring-side universal property of the literal four standard affine factors
over the actual old v=1 chart. The presentation is the accepted B4,
and restriction to the four single-variable factors preserves the old
coefficient ring and ξ₁,ξ₂,ξ₃,η₄ exactly. Consequently this can be used
through the Γ–Spec adjunction for the actual relative product, without
assuming a new ambient carrier or inverting Pᵥ.
-/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.W4Universal
universe u v
variable (K : Type u) [Field K]

abbrev W4SingleFactor := MvPolynomial Unit (OldVChart K)

def w4FactorLabel : W4ProjectiveRatio → OldVar
  | .xi1 => .xi1
  | .xi2 => .xi2
  | .xi3 => .xi3
  | .eta4 => .eta4

private def toW4Product (j : W4ProjectiveRatio) : W4SingleFactor K →+* W4ProductPoly K :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun _ => MvPolynomial.X j)

private theorem toW4Product_C (j : W4ProjectiveRatio) (a : OldVChart K) :
    toW4Product K j (MvPolynomial.C a) = MvPolynomial.C a := by
  simp only [toW4Product, MvPolynomial.eval₂Hom_C]
private theorem toW4Product_X (j : W4ProjectiveRatio) :
    toW4Product K j (MvPolynomial.X ()) = MvPolynomial.X j := by
  simp only [toW4Product, MvPolynomial.eval₂Hom_X']

/-- The original j-th one-variable factor in the exact flattened ambient ring. -/
def w4OriginalFactor (j : W4ProjectiveRatio) : W4SingleFactor K →+* B4 K :=
  (w4AmbientProductEquiv K).symm.toRingHom.comp (toW4Product K j)

theorem w4OriginalFactor_C (j : W4ProjectiveRatio) (a : OldVChart K) :
    w4OriginalFactor K j (MvPolynomial.C a) = w4ProductOldBase K a := by
  change (w4AmbientProductEquiv K).symm (toW4Product K j (MvPolynomial.C a)) = _
  rw [toW4Product_C, ← w4AmbientProduct_readOldBase, RingEquiv.symm_apply_apply]

private theorem w4OriginalProduct_ratio (j : W4ProjectiveRatio) :
    w4AmbientProductEquiv K (bVar K (w4FactorLabel j)) = MvPolynomial.X j := by
  cases j
  · exact w4AmbientProduct_readOriginalRatios K .xi1
  · exact w4AmbientProduct_readOriginalRatios K .xi2
  · exact w4AmbientProduct_readOriginalRatios K .xi3
  · exact w4AmbientProduct_readOriginalRatios K .eta4

theorem w4OriginalFactor_X (j : W4ProjectiveRatio) :
    w4OriginalFactor K j (MvPolynomial.X ()) = bVar K (w4FactorLabel j) := by
  change (w4AmbientProductEquiv K).symm (toW4Product K j (MvPolynomial.X ())) = _
  rw [toW4Product_X, ← w4OriginalProduct_ratio, RingEquiv.symm_apply_apply]

variable {S : Type v} [CommRing S]

def w4OriginalProductLift (c : OldVChart K →+* S)
    (f : W4ProjectiveRatio → (W4SingleFactor K →+* S)) : B4 K →+* S :=
  (MvPolynomial.eval₂Hom c (fun j => f j (MvPolynomial.X ()))).comp
    (w4AmbientProductEquiv K).toRingHom

theorem w4OriginalProductLift_C (c : OldVChart K →+* S)
    (f : W4ProjectiveRatio → (W4SingleFactor K →+* S)) (a : OldVChart K) :
    w4OriginalProductLift K c f (w4ProductOldBase K a) = c a := by
  change MvPolynomial.eval₂Hom c (fun j => f j (MvPolynomial.X ()))
      (w4AmbientProductEquiv K (w4ProductOldBase K a)) = c a
  rw [w4AmbientProduct_readOldBase, MvPolynomial.eval₂Hom_C]

theorem w4OriginalProductLift_X (c : OldVChart K →+* S)
    (f : W4ProjectiveRatio → (W4SingleFactor K →+* S)) (j : W4ProjectiveRatio) :
    w4OriginalProductLift K c f (bVar K (w4FactorLabel j)) = f j (MvPolynomial.X ()) := by
  change MvPolynomial.eval₂Hom c (fun j => f j (MvPolynomial.X ()))
      (w4AmbientProductEquiv K (bVar K (w4FactorLabel j))) = f j (MvPolynomial.X ())
  rw [w4OriginalProduct_ratio, MvPolynomial.eval₂Hom_X']

theorem w4OriginalProductLift_factor (c : OldVChart K →+* S)
    (f : W4ProjectiveRatio → (W4SingleFactor K →+* S))
    (hc : ∀ j a, f j (MvPolynomial.C a) = c a) (j : W4ProjectiveRatio) :
    (w4OriginalProductLift K c f).comp (w4OriginalFactor K j) = f j := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change w4OriginalProductLift K c f (w4OriginalFactor K j (MvPolynomial.C a)) = _
    rw [w4OriginalFactor_C, w4OriginalProductLift_C, hc]
  · intro e
    cases e
    change w4OriginalProductLift K c f (w4OriginalFactor K j (MvPolynomial.X ())) = _
    rw [w4OriginalFactor_X, w4OriginalProductLift_X]

theorem w4OriginalProductLift_unique (c : OldVChart K →+* S)
    (f : W4ProjectiveRatio → (W4SingleFactor K →+* S))
    (hc : ∀ j a, f j (MvPolynomial.C a) = c a)
    (F : B4 K →+* S) (hF : ∀ j, F.comp (w4OriginalFactor K j) = f j) :
    F = w4OriginalProductLift K c f := by
  have he : F.comp (w4AmbientProductEquiv K).symm.toRingHom =
      MvPolynomial.eval₂Hom c (fun j => f j (MvPolynomial.X ())) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change F ((w4AmbientProductEquiv K).symm (MvPolynomial.C a)) =
        MvPolynomial.eval₂Hom c (fun j => f j (MvPolynomial.X ())) (MvPolynomial.C a)
      have h := congrArg (fun φ : W4SingleFactor K →+* S => φ (MvPolynomial.C a)) (hF .xi1)
      change F (w4OriginalFactor K .xi1 (MvPolynomial.C a)) = f .xi1 (MvPolynomial.C a) at h
      rw [w4OriginalFactor_C, hc] at h
      rw [MvPolynomial.eval₂Hom_C, ← w4AmbientProduct_readOldBase K a, RingEquiv.symm_apply_apply]
      exact h
    · intro j
      change F ((w4AmbientProductEquiv K).symm (MvPolynomial.X j)) =
        MvPolynomial.eval₂Hom c (fun j => f j (MvPolynomial.X ())) (MvPolynomial.X j)
      have h := congrArg (fun φ : W4SingleFactor K →+* S => φ (MvPolynomial.X ())) (hF j)
      change F (w4OriginalFactor K j (MvPolynomial.X ())) = f j (MvPolynomial.X ()) at h
      rw [w4OriginalFactor_X] at h
      rw [MvPolynomial.eval₂Hom_X', ← w4OriginalProduct_ratio K j, RingEquiv.symm_apply_apply]
      exact h
  apply RingHom.ext
  intro a
  have h := congrArg (fun φ : W4ProductPoly K →+* S => φ (w4AmbientProductEquiv K a)) he
  change F ((w4AmbientProductEquiv K).symm (w4AmbientProductEquiv K a)) =
    w4OriginalProductLift K c f a at h
  simpa only [RingEquiv.symm_apply_apply] using h

#print axioms w4OriginalFactor_C
#print axioms w4OriginalFactor_X
#print axioms w4OriginalProductLift_factor
#print axioms w4OriginalProductLift_unique

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.W4Universal
end
