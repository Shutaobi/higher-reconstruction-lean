import D5GeoKMW4NativeClosedChartPresentation
import D5GeoKMW4NativeAmbientPushout
import Mathlib.AlgebraicGeometry.Scheme

/-!
The native closed W4 affine chart is cut out in the actual base change of
the original four-factor affine ambient. The original universal-to-native
square commutes on the entire ambient: the four ratios and the old
coefficient ring determine it. On Spec it is a closed embedding of
underlying spaces with the exact five-relation image. The actual inclusion
of this affine ambient into the original projective graph is still separate.
-/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.W4NativeSpecialization

open W4Universal AlgebraicGeometry CategoryTheory
universe u v
variable {K : Type u} [Field K]
variable (c : K) (i : {z : K // z ^ 2 = -1})

private theorem w4NativeAmbEval_C (a : VChart c i) :
    w4NativeAmbientEval c i (MvPolynomial.C a) = fourthPivotScalar c i a := by
  change fourthPivotMk c i (w4NativeEliminate c i (MvPolynomial.C a)) =
    fourthPivotMk c i (MvPolynomial.C a)
  rw [w4NativeEliminate, MvPolynomial.eval₂Hom_C]

private def w4NativeAmbPivotCoords : W4ProjectiveRatio → FourthPivot c i
  | .xi1 => fourthPivotP c i * fourthPivotScalar c i (headFactor c i 1) *
      fourthPivotScalar c i (headFactor c i 2)
  | .xi2 => fourthPivotP c i * fourthPivotScalar c i (headFactor c i 2)
  | .xi3 => fourthPivotP c i
  | .eta4 => fourthPivotQ c i

private theorem w4NativeAmbEval_X (j : W4ProjectiveRatio) :
    w4NativeAmbientEval c i (MvPolynomial.X j) = w4NativeAmbPivotCoords c i j := by
  change fourthPivotMk c i (w4NativeEliminate c i (MvPolynomial.X j)) = _
  rw [w4NativeEliminate, MvPolynomial.eval₂Hom_X']
  cases j
  · change fourthPivotMk c i (MvPolynomial.X false * MvPolynomial.C (headFactor c i 1) *
        MvPolynomial.C (headFactor c i 2)) = _
    rw [(fourthPivotMk c i).map_mul, (fourthPivotMk c i).map_mul]
    rfl
  · change fourthPivotMk c i (MvPolynomial.X false * MvPolynomial.C (headFactor c i 2)) = _
    rw [(fourthPivotMk c i).map_mul]
    rfl
  · rfl
  · rfl

private theorem w4UniversalAmbSpecialized_X (j : W4ProjectiveRatio) :
    w4PivotNative c i (ambientToE4 K (bVar K (w4FactorLabel j))) =
      w4NativeAmbPivotCoords c i j := by
  rw [universal_w4_read_ratio]
  cases j
  · change w4PivotNative c i (p4 K * eCoeff K (ell K 1) * eCoeff K (ell K 2)) = _
    simp only [(w4PivotNative c i).map_mul, w4PivotNative_P, w4PivotNative_C, w4CartanNative_ell,
      w4NativeAmbPivotCoords]
  · change w4PivotNative c i (p4 K * eCoeff K (ell K 2)) = _
    simp only [(w4PivotNative c i).map_mul, w4PivotNative_P, w4PivotNative_C, w4CartanNative_ell,
      w4NativeAmbPivotCoords]
  · exact w4PivotNative_P c i
  · exact w4PivotNative_Q c i

private theorem w4OriginalAmb_ringHom_ext {S : Type v} [CommRing S] {f g : B4 K →+* S}
    (hC : ∀ a : OldVChart K, f (w4ProductOldBase K a) = g (w4ProductOldBase K a))
    (hX : ∀ j : W4ProjectiveRatio, f (bVar K (w4FactorLabel j)) = g (bVar K (w4FactorLabel j))) :
    f = g := by
  let e := w4AmbientProductEquiv K
  have hk : f.comp e.symm.toRingHom = g.comp e.symm.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change f (e.symm (MvPolynomial.C a)) = g (e.symm (MvPolynomial.C a))
      rw [← w4AmbientProduct_readOldBase K a]
      simpa only [e, RingEquiv.symm_apply_apply] using hC a
    · intro j
      have h : e (bVar K (w4FactorLabel j)) = MvPolynomial.X j := by
        cases j
        · exact w4AmbientProduct_readOriginalRatios K .xi1
        · exact w4AmbientProduct_readOriginalRatios K .xi2
        · exact w4AmbientProduct_readOriginalRatios K .xi3
        · exact w4AmbientProduct_readOriginalRatios K .eta4
      change f (e.symm (MvPolynomial.X j)) = g (e.symm (MvPolynomial.X j))
      rw [← h, RingEquiv.symm_apply_apply]
      exact hX j
  apply RingHom.ext
  intro a
  have h := congrArg (fun F : W4ProductPoly K →+* S => F (e a)) hk
  change f (e.symm (e a)) = g (e.symm (e a)) at h
  simpa only [RingEquiv.symm_apply_apply] using h

/-- The chart quotient commutes with the exact original ambient specialization. -/
theorem w4NativeAmbientOriginalSquare :
    (w4NativeAmbientEval c i).comp (w4NativeAmbientBaseChange c i) =
      (w4PivotNative c i).comp (ambientToE4 K) := by
  apply w4OriginalAmb_ringHom_ext
  · intro a
    change w4NativeAmbientEval c i (w4NativeAmbientBaseChange c i (w4ProductOldBase K a)) =
      w4PivotNative c i (ambientToE4 K (w4ProductOldBase K a))
    rw [w4NativeAmbientBaseChange_old, w4NativeAmbEval_C]
    exact congrArg (fun F : OldVChart K →+* FourthPivot c i => F a) (w4Native_old_square c i)
  · intro j
    change w4NativeAmbientEval c i (w4NativeAmbientBaseChange c i (bVar K (w4FactorLabel j))) =
      w4PivotNative c i (ambientToE4 K (bVar K (w4FactorLabel j)))
    rw [w4NativeAmbientBaseChange_ratio, w4NativeAmbEval_X, w4UniversalAmbSpecialized_X]

def w4NativeClosedAmbientMap :
    Spec (CommRingCat.of (FourthPivot c i)) ⟶ Spec (CommRingCat.of (W4MarkedAmbientPoly c i)) :=
  Spec.map (CommRingCat.ofHom (w4NativeAmbientEval c i))

/-- Actual image on points, in the exact base-changed four-factor affine ambient. -/
theorem w4NativeClosedAmbientMap_range :
    Set.range (w4NativeClosedAmbientMap c i).base =
      PrimeSpectrum.zeroLocus (w4NativeClosedChartIdeal c i) := by
  change Set.range (PrimeSpectrum.comap (w4NativeAmbientEval c i)) =
    PrimeSpectrum.zeroLocus (w4NativeClosedChartIdeal c i)
  rw [PrimeSpectrum.range_comap_of_surjective _ _ (w4NativeAmbientEval_surjective c i),
    w4NativeAmbientEval_ker]

theorem w4NativeClosedAmbientMap_scheme_square :
    w4NativeClosedAmbientMap c i ≫ Spec.map (CommRingCat.ofHom (w4NativeAmbientBaseChange c i)) =
      Spec.map (CommRingCat.ofHom (w4PivotNative c i)) ≫ Spec.map (CommRingCat.ofHom (ambientToE4 K)) := by
  unfold w4NativeClosedAmbientMap
  simp only [← Spec.map_comp]
  exact congrArg (fun F : B4 K →+* FourthPivot c i => Spec.map (CommRingCat.ofHom F))
    (w4NativeAmbientOriginalSquare c i)

#print axioms w4NativeAmbientOriginalSquare
#print axioms w4NativeClosedAmbientMap_range
#print axioms w4NativeClosedAmbientMap_scheme_square

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.W4NativeSpecialization
end
