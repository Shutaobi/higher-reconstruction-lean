import D5ActualFirstWireRelativeAdjunctionCore

/-! The ambient first ratio tangent fixes the four original matrix
entries A,B,C,D in the literal raw ring. This is prior to both
incidence quotients and will identify the canonical residue
on the actual target hypersurface off their pivot loci. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5ActualAffine
universe u v
variable (K : Type u) [Field K]
variable {R : Type v} [CommRing R]
variable (f : FirstUProduct K →+* R)

private def firstRatioCoefficientJet : OldUBase K →+* TrivSqZeroExt R R :=
  (actualFirstWireRawAmbientJet K f).comp (MvPolynomial.C : OldUBase K →+* FirstUProduct K)
private def firstRatioCoefficientConstant : OldUBase K →+* TrivSqZeroExt R R :=
  (TrivSqZeroExt.inlHom R R).comp (f.comp (MvPolynomial.C : OldUBase K →+* FirstUProduct K))

private theorem firstRatioCoefficientJet_Z :
    firstRatioCoefficientJet K f (oldUZ K) = firstRatioCoefficientConstant K f (oldUZ K) := by
  change actualFirstWireRawAmbientJet K f (MvPolynomial.C (MvPolynomial.X (OldUParam.z))) =
    TrivSqZeroExt.inl (f (MvPolynomial.C (MvPolynomial.X (OldUParam.z))))
  rw [actualFirstWireRawAmbientJet, MvPolynomial.eval₂Hom_C, actualMvJet_X]

private theorem firstRatioCoefficientJet_root (j : Fin 5) :
    firstRatioCoefficientJet K f (oldURoot K j) =
      firstRatioCoefficientConstant K f (oldURoot K j) := by
  change actualFirstWireRawAmbientJet K f (MvPolynomial.C (MvPolynomial.X (OldUParam.root j))) =
    TrivSqZeroExt.inl (f (MvPolynomial.C (MvPolynomial.X (OldUParam.root j))))
  rw [actualFirstWireRawAmbientJet, MvPolynomial.eval₂Hom_C, actualMvJet_X]

private theorem firstRatioCoefficientJet_sigma (n : ℕ) :
    firstRatioCoefficientJet K f (oldUSigma K n) = firstRatioCoefficientConstant K f (oldUSigma K n) := by
  simp only [oldUSigma, map_sum, map_prod]
  exact Finset.sum_congr rfl (fun J _ => Finset.prod_congr rfl
    (fun j _ => firstRatioCoefficientJet_root K f j))

private theorem firstRatioCoefficientJet_P :
    firstRatioCoefficientJet K f (oldUP K) = firstRatioCoefficientConstant K f (oldUP K) := by
  simp only [oldUP, map_add, map_sub, map_mul, map_pow, firstRatioCoefficientJet_Z,
    firstRatioCoefficientJet_sigma]

private theorem firstRatioCoefficientJet_S :
    firstRatioCoefficientJet K f (oldUS K) = firstRatioCoefficientConstant K f (oldUS K) := by
  simp only [oldUS, map_sub, map_mul, firstRatioCoefficientJet_Z, firstRatioCoefficientJet_sigma]

private theorem firstRatioJet_X (j : Bool) :
    actualFirstWireRawAmbientJet K f (MvPolynomial.X j) = TrivSqZeroExt.inl (f (MvPolynomial.X j)) :=
  MvPolynomial.eval₂Hom_X' _ _ _

private theorem firstRatioJet_constant_C (z : OldUBase K)
    (hz : firstRatioCoefficientJet K f z = firstRatioCoefficientConstant K f z) :
    actualFirstWireRawAmbientJet K f (MvPolynomial.C z) = TrivSqZeroExt.inl (f (MvPolynomial.C z)) :=
  hz

theorem actualFirstWire_ratioJet_A :
    actualFirstWireRawAmbientJet K f (firstUProdA K) = TrivSqZeroExt.inl (f (firstUProdA K)) := by
  let g := actualFirstWireRawAmbientJet K f
  let h := (TrivSqZeroExt.inlHom R R).comp f
  have hx : g (MvPolynomial.X false) = h (MvPolynomial.X false) :=
    firstRatioJet_X K f false
  have hz : g (MvPolynomial.C (oldUP K)) = h (MvPolynomial.C (oldUP K)) :=
    firstRatioCoefficientJet_P K f
  change g (firstUProdA K) = h (firstUProdA K)
  rw [firstUProdA, firstUProdX, map_sub, map_sub, hx, hz]

theorem actualFirstWire_ratioJet_B :
    actualFirstWireRawAmbientJet K f (firstUProdB K) = TrivSqZeroExt.inl (f (firstUProdB K)) := by
  let g := actualFirstWireRawAmbientJet K f
  let h := (TrivSqZeroExt.inlHom R R).comp f
  have hx : g (MvPolynomial.X true) = h (MvPolynomial.X true) :=
    firstRatioJet_X K f true
  have hz : g (MvPolynomial.C (oldUS K)) = h (MvPolynomial.C (oldUS K)) :=
    firstRatioCoefficientJet_S K f
  change g (firstUProdB K) = h (firstUProdB K)
  rw [firstUProdB, firstUProdY, map_sub, map_sub, hx, hz]

theorem actualFirstWire_ratioJet_C :
    actualFirstWireRawAmbientJet K f (firstUProdC K) = TrivSqZeroExt.inl (f (firstUProdC K)) := by
  let g := actualFirstWireRawAmbientJet K f
  let h := (TrivSqZeroExt.inlHom R R).comp f
  have hx : g (MvPolynomial.X false) = h (MvPolynomial.X false) :=
    firstRatioJet_X K f false
  have hz : g (MvPolynomial.C (oldUP K)) = h (MvPolynomial.C (oldUP K)) :=
    firstRatioCoefficientJet_P K f
  change g (firstUProdC K) = h (firstUProdC K)
  rw [firstUProdC, firstUProdX, map_add, map_add, hx, hz]

theorem actualFirstWire_ratioJet_D :
    actualFirstWireRawAmbientJet K f (firstUProdD K) = TrivSqZeroExt.inl (f (firstUProdD K)) := by
  let g := actualFirstWireRawAmbientJet K f
  let h := (TrivSqZeroExt.inlHom R R).comp f
  change g (firstUProdD K) = h (firstUProdD K)
  simp only [firstUProdD, firstUProdY, map_add, map_mul]
  have hZ : g (MvPolynomial.C (oldUZ K)) = h (MvPolynomial.C (oldUZ K)) :=
    firstRatioCoefficientJet_Z K f
  have hS : g (MvPolynomial.C (oldUS K)) = h (MvPolynomial.C (oldUS K)) :=
    firstRatioCoefficientJet_S K f
  have hT : firstRatioCoefficientJet K f (2 * oldUSigma K 5) =
      firstRatioCoefficientConstant K f (2 * oldUSigma K 5) := by
    simp only [map_mul, map_ofNat, firstRatioCoefficientJet_sigma]
  have hY : g (MvPolynomial.X true) = h (MvPolynomial.X true) := firstRatioJet_X K f true
  have hz : g (MvPolynomial.C (2 * oldUSigma K 5)) = h (MvPolynomial.C (2 * oldUSigma K 5)) := hT
  rw [hZ, hS, hY, hz]

#print axioms actualFirstWire_ratioJet_A
#print axioms actualFirstWire_ratioJet_B
#print axioms actualFirstWire_ratioJet_C
#print axioms actualFirstWire_ratioJet_D
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
