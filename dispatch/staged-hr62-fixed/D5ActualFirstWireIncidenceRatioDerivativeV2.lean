import D5ActualFirstWireRatioJetConstants

/-! Derivatives of the four actual incidence equations along the original
ratio direction, before either incidence equation is set to zero. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5ActualAffine
universe u v
variable (K : Type u) [Field K]
variable {R : Type v} [CommRing R]
variable (f : FirstUProduct K →+* R)

theorem actualFirstU_wireB_ratioDerivative :
    (actualFirstWireRawAmbientJet K f (firstUProdWireB K)).snd = - f (firstUProdA K) := by
  change (actualFirstWireRawAmbientJet K f
    (firstUProdB K - firstFullWireRatio K * firstUProdA K)).snd = _
  rw [map_sub, map_mul, actualFirstWire_ratioJet_B, actualFirstWireRawAmbientJet_ratio,
    actualFirstWire_ratioJet_A]
  rw [TrivSqZeroExt.snd_sub, actualJet_snd_mul]
  simp

theorem actualFirstU_wireC_ratioDerivative :
    (actualFirstWireRawAmbientJet K f (firstUProdWireC K)).snd = f (firstUProdD K) := by
  change (actualFirstWireRawAmbientJet K f
    (firstUProdC K + firstFullWireRatio K * firstUProdD K)).snd = _
  rw [map_add, map_mul, actualFirstWire_ratioJet_C, actualFirstWireRawAmbientJet_ratio,
    actualFirstWire_ratioJet_D]
  rw [TrivSqZeroExt.snd_add, actualJet_snd_mul]
  simp

theorem actualFirstV_wireA_ratioDerivative :
    (actualFirstWireRawAmbientJet K f (firstVProdWireA K)).snd = - f (firstUProdB K) := by
  change (actualFirstWireRawAmbientJet K f
    (firstUProdA K - firstFullWireRatio K * firstUProdB K)).snd = _
  rw [map_sub, map_mul, actualFirstWire_ratioJet_A, actualFirstWireRawAmbientJet_ratio,
    actualFirstWire_ratioJet_B]
  rw [TrivSqZeroExt.snd_sub, actualJet_snd_mul]
  simp

theorem actualFirstV_wireD_ratioDerivative :
    (actualFirstWireRawAmbientJet K f (firstVProdWireD K)).snd = f (firstUProdC K) := by
  change (actualFirstWireRawAmbientJet K f
    (firstFullWireRatio K * firstUProdC K + firstUProdD K)).snd = _
  rw [map_add, map_mul, actualFirstWire_ratioJet_D, actualFirstWireRawAmbientJet_ratio,
    actualFirstWire_ratioJet_C]
  rw [TrivSqZeroExt.snd_add, actualJet_snd_mul]
  simp

theorem actualFirstWire_targetF_ratioDerivative :
    (actualFirstWireRawAmbientJet K f (firstUProdF K)).snd = 0 := by
  rw [firstUProdF, map_add, map_mul, map_mul, actualFirstWire_ratioJet_A, actualFirstWire_ratioJet_C,
    actualFirstWire_ratioJet_B, actualFirstWire_ratioJet_D]
  rw [TrivSqZeroExt.snd_add, actualJet_snd_mul, actualJet_snd_mul]
  simp

#print axioms actualFirstU_wireB_ratioDerivative
#print axioms actualFirstU_wireC_ratioDerivative
#print axioms actualFirstV_wireA_ratioDerivative
#print axioms actualFirstV_wireD_ratioDerivative
#print axioms actualFirstWire_targetF_ratioDerivative
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
