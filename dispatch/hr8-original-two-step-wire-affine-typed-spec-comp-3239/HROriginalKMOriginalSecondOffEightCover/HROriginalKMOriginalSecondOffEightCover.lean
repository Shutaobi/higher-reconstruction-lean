import HROriginalKMOriginalSecondOffEight
import HROriginalKMOriginalResidualOffLiteralCover

/-! The eight pieces cover exactly the image needed for the original
affine section complement. On the V part we use its same original
wire prime, transporting the literal marked roots, not arbitrary
compatibility of pointwise chosen primitive opens. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSecondOffEightCover
open W4Universal HROriginalFirstWire HROriginalFirstRefinement HROriginalSecondToFirst
open HROriginalSecondOffEight HROriginalResidualOffWireReads HROriginalResidualOffLiteralCover
open HROriginalKMPrincipalRingScheme HROriginalKMOriginalWireArcEquation
open HROriginalWireBase (vProjection)
universe u
variable {K : Type u} [Field K] [CharZero K]

omit [CharZero K] in
theorem originalOldVIntoFirst_wire_read :
    originalOldVIntoFirst K ≫ toOriginalHypersurface K = exactSpecMap (residualWireRead K) := by
  rw [originalOldVIntoFirst, Category.assoc,
    show vIntoWire K ≫ toOriginalHypersurface K = vProjection K from projection_on_v K]
  have h : (actualFirstVCutEquiv K).toCommRingCatIso.hom =
      CommRingCat.ofHom (actualFirstVCutEquiv K).toRingHom := rfl
  simp only [oldVCutIso, vProjection, exactSpecMap, residualWireRead, h, ← Spec.map_comp]
  apply congrArg (fun f : CommRingCat.of (HROriginalWireBase.Surface K) ⟶ CommRingCat.of (OldVChart K) => Spec.map f)
  apply CommRingCat.hom_ext
  rfl

variable {T : Scheme.{u}} (c i : K) (hi : i ^ 2 = -1)
variable (f : T ⟶ firstWire K) (t : T ⟶ Spec (CommRingCat.of (Surface c)))
variable (hf : f ≫ toOriginalHypersurface K = t ≫ exactSpecMap (wireToAffineArc c i hi))

omit [CharZero K] in
include hf in
theorem offSecond_same_wire_primes (x : T) (p : PrimeSpectrum (OldVChart K))
    (hp : (originalOldVIntoFirst K).base p = f.base x)
    (a : HROriginalWireBase.Surface K) :
    residualWireRead K a ∈ p.asIdeal ↔ wireToAffineArc c i hi a ∈ (t.base x).asIdeal := by
  have h : (exactSpecMap (residualWireRead K)).base p =
      (exactSpecMap (wireToAffineArc c i hi)).base (t.base x) := by
    rw [← originalOldVIntoFirst_wire_read, Scheme.comp_base_apply, hp, ← Scheme.comp_base_apply,
      hf, Scheme.comp_base_apply]
  have he := congrArg (fun q : PrimeSpectrum (HROriginalWireBase.Surface K) => q.asIdeal) h
  change Ideal.comap (residualWireRead K) p.asIdeal =
    Ideal.comap (wireToAffineArc c i hi) (t.base x).asIdeal at he
  change a ∈ Ideal.comap (residualWireRead K) p.asIdeal ↔
    a ∈ Ideal.comap (wireToAffineArc c i hi) (t.base x).asIdeal
  rw [he]

include hf in
theorem offSecondEight_covers_affine_image
    (avoids : ∀ x : T, offSectionDy c ∉ (t.base x).asIdeal ∨ offSectionDz c ∉ (t.base x).asIdeal)
    (x : T) :
    ∃ j, f.base x ∈ Set.range (originalSecondOffOpen K j).base := by
  rcases original_v_pu_cover K (f.base x) with ⟨v, hv⟩ | ⟨u, hu⟩
  · let p : PrimeSpectrum (OldVChart K) := (oldVCutIso K).inv.base v
    have hp₀ : (oldVCutIso K).hom.base p = v := by
      change (oldVCutIso K).hom.base ((oldVCutIso K).inv.base v) = v
      rw [← Scheme.comp_base_apply, Iso.inv_hom_id]
      rfl
    have hp : (originalOldVIntoFirst K).base p = f.base x := by
      rw [originalOldVIntoFirst, Scheme.comp_base_apply, hp₀, hv]
    have hlocal (b : ResidualOffLabel) (hb : oldResidualOffDen K b ∉ p.asIdeal) :
        f.base x ∈ Set.range (originalSecondOffOpen K (some b)).base := by
      have hmem : p ∈ Set.range (oldResidualOffOpen K b).base := by
        rw [oldResidualOffOpen, exactPrincipalSpec_range]
        exact hb
      obtain ⟨y, hy⟩ := hmem
      refine ⟨y, ?_⟩
      rw [originalSecondOffOpen, Scheme.comp_base_apply, hy, hp]
    rcases residualOffLiteralCover_at_same_wire c i hi p (t.base x)
      (offSecond_same_wire_primes c i hi f t hf x p hp) (avoids x) with hx | hy | h
    · exact ⟨some (.inr false), hlocal (.inr false) hx⟩
    · exact ⟨some (.inr true), hlocal (.inr true) hy⟩
    · obtain ⟨r, hr⟩ := h
      exact ⟨some (.inl r), hlocal (.inl r) hr⟩
  · exact ⟨none, u, hu⟩

#print axioms originalOldVIntoFirst_wire_read
#print axioms offSecond_same_wire_primes
#print axioms offSecondEight_covers_affine_image
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSecondOffEightCover
