import D5GeoKMOriginalFirstUWireSide
import D5GeoKMOriginalFirstWireAmbientSideRead

/-! Whole original u=1 cut as the exact one-variable reversed side over
the same wire. Neither inverse inverts V or Pu. The image of Pu is the
same explicit marked product and will be used only in the next cut. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstUWireSide
open HROriginalWireBase HROriginalFirstVWireSide HROriginalWireSideRead WireSideBaseChange
universe u
variable (K : Type u) [Field K]

def originalUOneVarToCut : Chart (originalUWireSide K) →+* FirstUProductCut K :=
  sideLift (originalUWireSide K) (uRead K) (originalUSurface_ratio K)
    (originalUSurface_firstCut_relA K) (originalUSurface_firstCut_relD K)

theorem originalUOneVarToCut_coeff (a : HROriginalWireBase.Surface K) :
    originalUOneVarToCut K (sideBase (originalUWireSide K) a) = uRead K a :=
  sideLift_C (originalUWireSide K) _ _ _ _ a

theorem originalUOneVarToCut_ratio :
    originalUOneVarToCut K (coord (originalUWireSide K)) = originalUSurface_ratio K :=
  sideLift_X (originalUWireSide K) _ _ _ _

private theorem originalU_ambient_toSide_B :
    originalWireSideAmbientRead K (originalUWireSide K) (firstUProdWireB K) = 0 := by
  rw [firstUProdWireB, map_sub, map_mul, originalWireSideAmbientRead_C, originalWireSideAmbientCoeff_u]
  rw [← rawUB_read, ← rawUA_read, originalWireSideAmbientRead_inWire, originalWireSideAmbientRead_inWire]
  exact chart_side_relA (originalUWireSide K)

private theorem originalU_ambient_toSide_C :
    originalWireSideAmbientRead K (originalUWireSide K) (firstUProdWireC K) = 0 := by
  rw [firstUProdWireC, map_add, map_mul, originalWireSideAmbientRead_C, originalWireSideAmbientCoeff_u]
  rw [← rawUC_read, ← rawUD_read, originalWireSideAmbientRead_inWire, originalWireSideAmbientRead_inWire, add_comm]
  exact chart_side_relD (originalUWireSide K)

def originalUCutToOneVar : FirstUProductCut K →+* Chart (originalUWireSide K) :=
  Ideal.Quotient.lift (firstUProdWireIdeal K) (originalWireSideAmbientRead K (originalUWireSide K)) (by
    have h : firstUProdWireIdeal K ≤ RingHom.ker (originalWireSideAmbientRead K (originalUWireSide K)) := by
      refine Ideal.span_le.mpr ?_
      intro a ha
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
      rcases ha with rfl | rfl
      · exact RingHom.mem_ker.mpr (originalU_ambient_toSide_B K)
      · exact RingHom.mem_ker.mpr (originalU_ambient_toSide_C K)
    exact fun _ ha => RingHom.mem_ker.mp (h ha))

theorem originalUCutToOneVar_mk (a : FirstUProduct K) :
    originalUCutToOneVar K (firstUProductCutRead K a) = originalWireSideAmbientRead K (originalUWireSide K) a :=
  Ideal.Quotient.lift_mk _ _ _

theorem originalUCutToOneVar_wire :
    (originalUCutToOneVar K).comp (uRead K) = sideBase (originalUWireSide K) := by
  apply Ideal.Quotient.ringHom_ext
  apply RingHom.ext
  intro a
  change originalUCutToOneVar K (uRead K (Ideal.Quotient.mk (EquationIdeal K) a)) = _
  rw [originalUSurface_mk, originalUCutToOneVar_mk, originalWireSideAmbientRead_inWire]
  rfl

theorem originalUCutToOneVar_ratio :
    originalUCutToOneVar K (originalUSurface_ratio K) = coord (originalUWireSide K) := by
  rw [originalUSurface_ratio, originalUCutToOneVar_mk, originalWireSideAmbientRead_C,
    originalWireSideAmbientCoeff_u]

private theorem originalUCutToOneVar_roundtrip :
    (originalUCutToOneVar K).comp (originalUOneVarToCut K) = RingHom.id (Chart (originalUWireSide K)) := by
  apply side_hom_ext (originalUWireSide K)
  · intro a
    change originalUCutToOneVar K (originalUOneVarToCut K (sideBase (originalUWireSide K) a)) = _
    rw [originalUOneVarToCut_coeff]
    exact DFunLike.congr_fun (originalUCutToOneVar_wire K) a
  · change originalUCutToOneVar K (originalUOneVarToCut K (coord (originalUWireSide K))) = _
    rw [originalUOneVarToCut_ratio, originalUCutToOneVar_ratio]
    rfl

private theorem originalUOneVarToCut_rawWire (a : Raw K) :
    originalUOneVarToCut K (originalWireSideRawWire K (originalUWireSide K) a) =
      firstUProductCutRead K (rawInAmbient K a) :=
  (originalUOneVarToCut_coeff K (Ideal.Quotient.mk (EquationIdeal K) a)).trans (originalUSurface_mk K a)

private theorem originalUOneVarToCut_coeff_roundtrip :
    (originalUOneVarToCut K).comp (originalWireSideAmbientCoeff K (originalUWireSide K)) =
      (firstUProductCutRead K).comp MvPolynomial.C := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change originalUOneVarToCut K (originalWireSideAmbientCoeff K (originalUWireSide K) (MvPolynomial.C a)) = _
    rw [originalWireSideAmbientCoeff_k, originalUOneVarToCut_rawWire, rawInAmbient, MvPolynomial.map_C,
      coeffInAmbient, MvPolynomial.eval₂Hom_C]
    rfl
  · intro j
    cases j with
    | v =>
      change originalUOneVarToCut K (originalWireSideAmbientCoeff K (originalUWireSide K) (oldUV K)) =
        originalUSurface_ratio K
      rw [originalWireSideAmbientCoeff_u, originalUOneVarToCut_ratio]
    | z =>
      have hz : coeffInAmbient K (z K) = oldUZ K := MvPolynomial.eval₂Hom_X' _ _ _
      change originalUOneVarToCut K (originalWireSideAmbientCoeff K (originalUWireSide K) (oldUZ K)) =
        firstUProductCutRead K (MvPolynomial.C (oldUZ K))
      rw [originalWireSideAmbientCoeff_z, originalUOneVarToCut_rawWire, rawInAmbient, MvPolynomial.map_C, hz]
    | root k =>
      have hk : coeffInAmbient K (root K k) = oldURoot K k := MvPolynomial.eval₂Hom_X' _ _ _
      change originalUOneVarToCut K (originalWireSideAmbientCoeff K (originalUWireSide K) (oldURoot K k)) =
        firstUProductCutRead K (MvPolynomial.C (oldURoot K k))
      rw [originalWireSideAmbientCoeff_root, originalUOneVarToCut_rawWire, rawInAmbient, MvPolynomial.map_C, hk]

private theorem originalUOneVarToCut_roundtrip :
    (originalUOneVarToCut K).comp (originalUCutToOneVar K) = RingHom.id (FirstUProductCut K) := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro a
    change originalUOneVarToCut K (originalUCutToOneVar K (firstUProductCutRead K (MvPolynomial.C a))) = _
    rw [originalUCutToOneVar_mk, originalWireSideAmbientRead_C]
    exact DFunLike.congr_fun (originalUOneVarToCut_coeff_roundtrip K) a
  · intro j
    change originalUOneVarToCut K (originalUCutToOneVar K (firstUProductCutRead K (MvPolynomial.X j))) = _
    rw [originalUCutToOneVar_mk, originalWireSideAmbientRead_X, originalUOneVarToCut_rawWire,
      rawInAmbient, MvPolynomial.map_X]
    rfl

def originalUWirePresentation : FirstUProductCut K ≃+* Chart (originalUWireSide K) :=
  RingEquiv.ofRingHom (originalUCutToOneVar K) (originalUOneVarToCut K)
    (originalUCutToOneVar_roundtrip K) (originalUOneVarToCut_roundtrip K)

theorem originalUWirePresentation_wire :
    (originalUWirePresentation K).toRingHom.comp (uRead K) = sideBase (originalUWireSide K) :=
  originalUCutToOneVar_wire K

theorem originalUWirePresentation_ratio :
    originalUWirePresentation K (originalUSurface_ratio K) = coord (originalUWireSide K) :=
  originalUCutToOneVar_ratio K

theorem originalUWirePresentation_Pu :
    originalUWirePresentation K (firstUProductCutRead K (MvPolynomial.C (oldUPu K))) =
      originalWireSideAmbientCoeff K (originalUWireSide K) (oldUPu K) := by
  change originalUCutToOneVar K (firstUProductCutRead K (MvPolynomial.C (oldUPu K))) = _
  rw [originalUCutToOneVar_mk, originalWireSideAmbientRead_C]

#print axioms originalUWirePresentation
#print axioms originalUWirePresentation_wire
#print axioms originalUWirePresentation_ratio
#print axioms originalUWirePresentation_Pu
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstUWireSide
