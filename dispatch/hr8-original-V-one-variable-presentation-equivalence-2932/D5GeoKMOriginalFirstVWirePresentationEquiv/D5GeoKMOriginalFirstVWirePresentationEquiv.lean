import D5GeoKMOriginalFirstVWirePresentationMaps

/-! The isomorphism of the original v=1 cut and the literal one-variable
V side over the original wire surface. We descend on exactly the two
original relators and verify both inverse ring maps on all generators.
The old U coordinate and all original scalars are part of the result. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVWireSide
open HROriginalWireBase WireSideBaseChange
universe u
variable (K : Type u) [Field K]

private theorem firstV_wireMap_z : coeffInAmbient K (z K) = oldUZ K :=
  MvPolynomial.eval₂Hom_X' _ _ _
private theorem firstV_wireMap_root (j : Fin 5) : coeffInAmbient K (root K j) = oldURoot K j :=
  MvPolynomial.eval₂Hom_X' _ _ _
private theorem firstV_wireMap_sigma (n : ℕ) : coeffInAmbient K (sigma K n) = oldUSigma K n := by
  simp only [sigma, oldUSigma, map_sum, map_prod, firstV_wireMap_root]
private theorem firstV_wireMap_p : coeffInAmbient K (p K) = oldUP K := by
  simp only [p, oldUP, map_pow, map_sub, map_mul, map_add, firstV_wireMap_z, firstV_wireMap_sigma]
private theorem firstV_wireMap_s : coeffInAmbient K (s K) = oldUS K := by
  simp only [s, oldUS, map_sub, map_mul, firstV_wireMap_z, firstV_wireMap_sigma]

private theorem firstV_ambient_rawA : rawInAmbient K (rawA K) = firstUProdA K := by
  simp only [rawA, rawInAmbient, firstUProdA, firstUProdX, x, map_sub, MvPolynomial.map_X,
    MvPolynomial.map_C, firstV_wireMap_p]
private theorem firstV_ambient_rawB : rawInAmbient K (rawB K) = firstUProdB K := by
  simp only [rawB, rawInAmbient, firstUProdB, firstUProdY, y, map_sub, MvPolynomial.map_X,
    MvPolynomial.map_C, firstV_wireMap_s]
private theorem firstV_ambient_rawC : rawInAmbient K (rawC K) = firstUProdC K := by
  simp only [rawC, rawInAmbient, firstUProdC, firstUProdX, x, map_add, MvPolynomial.map_X,
    MvPolynomial.map_C, firstV_wireMap_p]
private theorem firstV_ambient_rawD : rawInAmbient K (rawD K) = firstUProdD K := by
  simp only [rawD, rawInAmbient, firstUProdD, firstUProdY, y, map_add, map_mul, MvPolynomial.map_X,
    MvPolynomial.map_C, map_ofNat, firstV_wireMap_s, firstV_wireMap_z, firstV_wireMap_sigma]

private theorem firstV_ambient_toOneVarA :
    originalVOneVarAmbientRead K (firstVProdWireA K) = 0 := by
  rw [firstVProdWireA, map_sub, map_mul, originalVOneVarAmbientRead_C, originalVOneVarAmbientCoeff_u]
  rw [← firstV_ambient_rawA, ← firstV_ambient_rawB, originalVOneVarAmbientRead_inWire, originalVOneVarAmbientRead_inWire]
  exact chart_side_relA (originalVWireSide K)

private theorem firstV_ambient_toOneVarD :
    originalVOneVarAmbientRead K (firstVProdWireD K) = 0 := by
  rw [firstVProdWireD, map_add, map_mul, originalVOneVarAmbientRead_C, originalVOneVarAmbientCoeff_u]
  rw [← firstV_ambient_rawC, ← firstV_ambient_rawD, originalVOneVarAmbientRead_inWire, originalVOneVarAmbientRead_inWire]
  exact chart_side_relD (originalVWireSide K)

def originalVCutToOneVar : FirstVProductCut K →+* OriginalVOneVarChart K :=
  Ideal.Quotient.lift (firstVProdWireIdeal K) (originalVOneVarAmbientRead K) (by
    have h : firstVProdWireIdeal K ≤ RingHom.ker (originalVOneVarAmbientRead K) := by
      refine Ideal.span_le.mpr ?_
      intro a ha
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
      rcases ha with rfl | rfl
      · exact RingHom.mem_ker.mpr (firstV_ambient_toOneVarA K)
      · exact RingHom.mem_ker.mpr (firstV_ambient_toOneVarD K)
    exact fun _ ha => RingHom.mem_ker.mp (h ha))

theorem originalVCutToOneVar_mk (a : FirstUProduct K) :
    originalVCutToOneVar K (firstVProductCutRead K a) = originalVOneVarAmbientRead K a :=
  Ideal.Quotient.lift_mk _ _ _ a

theorem originalVCutToOneVar_wire :
    (originalVCutToOneVar K).comp (vRead K) = sideBase (originalVWireSide K) := by
  apply Ideal.Quotient.ringHom_ext
  apply RingHom.ext
  intro a
  change originalVCutToOneVar K (vRead K (Ideal.Quotient.mk (EquationIdeal K) a)) = _
  rw [originalVSurface_mk, originalVCutToOneVar_mk, originalVOneVarAmbientRead_inWire]
  rfl

theorem originalVCutToOneVar_ratio :
    originalVCutToOneVar K (originalVSurface_ratio K) = coord (originalVWireSide K) := by
  rw [originalVSurface_ratio, originalVCutToOneVar_mk, originalVOneVarAmbientRead_C, originalVOneVarAmbientCoeff_u]

private theorem originalVCutToOneVar_roundtrip :
    (originalVCutToOneVar K).comp (originalVOneVarToCut K) = RingHom.id (OriginalVOneVarChart K) := by
  apply side_hom_ext (originalVWireSide K)
  · intro a
    change originalVCutToOneVar K (originalVOneVarToCut K (sideBase (originalVWireSide K) a)) = _
    rw [originalVOneVarToCut_coeff]
    exact DFunLike.congr_fun (originalVCutToOneVar_wire K) a
  · change originalVCutToOneVar K (originalVOneVarToCut K (coord (originalVWireSide K))) = _
    rw [originalVOneVarToCut_ratio, originalVCutToOneVar_ratio]
    rfl

private theorem originalVOneVarToCut_rawWire (a : Raw K) :
    originalVOneVarToCut K (originalVOneVarRawWire K a) = firstVProductCutRead K (rawInAmbient K a) :=
  (originalVOneVarToCut_coeff K (Ideal.Quotient.mk (EquationIdeal K) a)).trans (originalVSurface_mk K a)

private theorem originalVOneVarToCut_coeff_roundtrip :
    (originalVOneVarToCut K).comp (originalVOneVarAmbientCoeff K) =
      (firstVProductCutRead K).comp MvPolynomial.C := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change originalVOneVarToCut K (originalVOneVarAmbientCoeff K (MvPolynomial.C a)) = _
    rw [originalVOneVarAmbientCoeff_k, originalVOneVarToCut_rawWire, rawInAmbient, MvPolynomial.map_C,
      coeffInAmbient, MvPolynomial.eval₂Hom_C]
    rfl
  · intro j
    cases j with
    | v =>
      change originalVOneVarToCut K (originalVOneVarAmbientCoeff K (oldUV K)) = originalVSurface_ratio K
      rw [originalVOneVarAmbientCoeff_u, originalVOneVarToCut_ratio]
    | z =>
      change originalVOneVarToCut K (originalVOneVarAmbientCoeff K (oldUZ K)) =
        firstVProductCutRead K (MvPolynomial.C (oldUZ K))
      rw [originalVOneVarAmbientCoeff_z, originalVOneVarToCut_rawWire, rawInAmbient,
        MvPolynomial.map_C, firstV_wireMap_z]
    | root k =>
      change originalVOneVarToCut K (originalVOneVarAmbientCoeff K (oldURoot K k)) =
        firstVProductCutRead K (MvPolynomial.C (oldURoot K k))
      rw [originalVOneVarAmbientCoeff_root, originalVOneVarToCut_rawWire, rawInAmbient,
        MvPolynomial.map_C, firstV_wireMap_root]

private theorem originalVOneVarToCut_roundtrip :
    (originalVOneVarToCut K).comp (originalVCutToOneVar K) = RingHom.id (FirstVProductCut K) := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro a
    change originalVOneVarToCut K (originalVCutToOneVar K (firstVProductCutRead K (MvPolynomial.C a))) = _
    rw [originalVCutToOneVar_mk, originalVOneVarAmbientRead_C]
    exact DFunLike.congr_fun (originalVOneVarToCut_coeff_roundtrip K) a
  · intro j
    change originalVOneVarToCut K (originalVCutToOneVar K (firstVProductCutRead K (MvPolynomial.X j))) = _
    rw [originalVCutToOneVar_mk, originalVOneVarAmbientRead_X, originalVOneVarToCut_rawWire,
      rawInAmbient, MvPolynomial.map_X]
    rfl

def originalVWirePresentation : FirstVProductCut K ≃+* OriginalVOneVarChart K :=
  RingEquiv.ofRingHom (originalVCutToOneVar K) (originalVOneVarToCut K)
    (originalVCutToOneVar_roundtrip K) (originalVOneVarToCut_roundtrip K)

theorem originalVWirePresentation_wire :
    (originalVWirePresentation K).toRingHom.comp (vRead K) = sideBase (originalVWireSide K) :=
  originalVCutToOneVar_wire K

theorem originalVWirePresentation_ratio :
    originalVWirePresentation K (originalVSurface_ratio K) = coord (originalVWireSide K) :=
  originalVCutToOneVar_ratio K

#print axioms originalVCutToOneVar_mk
#print axioms originalVWirePresentation
#print axioms originalVWirePresentation_wire
#print axioms originalVWirePresentation_ratio
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVWireSide
