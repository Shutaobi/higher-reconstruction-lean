import D5GeoKMUniversalSixthActualGraphRatios

/-!
The actual four regular sixth chart ratios become units on its genuine
old reciprocal D(V). In any of the sixteen standard projective frames,
the actual alternate dense chart therefore has defined affine readings.
Its schematic affine kernel quotient forces every flipped coordinate
to be a unit. Thus no extra prime over D(P_u) appears in those alternate
frames outside the specified sixth affine frame. The comparison of this
dense evaluation with the old marked graph and global gluing are separate.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open scoped BigOperators
universe u
variable (K : Type u) [Field K] [CharZero K]

omit [CharZero K] in
private theorem sixthLastLambda_dvd_Pu : oldULambda K 4 ∣ oldUPu K := by
  refine ⟨∏ k ∈ ({4} : Finset (Fin 5))ᶜ, oldULambda K k, ?_⟩
  simpa only [Finset.prod_singleton] using
    (Finset.prod_mul_prod_compl ({4} : Finset (Fin 5)) (oldULambda K)).symm

omit [CharZero K] in
private theorem sixthLastLambda_unit_on_Pu :
    IsUnit (oldUBaseToPu K (oldULambda K 4)) :=
  IsLocalization.Away.isUnit_of_dvd (S := OldUPrincipal K) (oldUCoeff K (oldUPu K))
    (map_dvd (oldUCoeff K) (sixthLastLambda_dvd_Pu K))

private theorem sixthActualDense_numerator_isUnit (j : Fin 4) :
    IsUnit (oldUPrincipalVRead K (oldUBaseToPu K (universalSixthGraphNumerator K j))) := by
  let f : OldUBase K →+* OldUPrincipalV K := (oldUPrincipalVRead K).comp (oldUBaseToPu K)
  have hv : IsUnit (f (oldUV K)) :=
    IsLocalization.Away.algebraMap_isUnit (S := OldUPrincipalV K) (oldUBaseToPu K (oldUV K))
  change IsUnit (f (universalSixthGraphNumerator K j))
  by_cases hj : j.val = 3
  · rw [universalSixthGraphNumerator, if_pos hj, map_mul]
    exact hv.mul (IsUnit.map (oldUPrincipalVRead K) (sixthLastLambda_unit_on_Pu K))
  · rw [universalSixthGraphNumerator, if_neg hj, map_mul, map_pow]
    exact (hv.pow _).mul (IsUnit.map (oldUPrincipalVRead K) (actual_oldU_H_unit_on_universal_Pu K))

/-- Every actual projective ratio, in its chosen sixth chart frame, is
a unit after restriction to the true old overlap. -/
theorem sixthActualDense_ratio_isUnit (j : Fin 4) :
    IsUnit (oldUPrincipalVRead K (universalSixthGraphRatio K j)) := by
  let ρ := oldUPrincipalVRead K
  let a := ρ (universalSixthGraphRatio K j)
  let d := ρ (oldUBaseToPu K (universalSixthGraphDenominator K j))
  let p := ρ (oldUBaseToPu K (universalSixthGraphNumerator K j))
  have h : a * d = p := by
    simpa only [map_mul] using congrArg ρ (universalSixthGraphRatio_mul_denominator K j)
  have hp : IsUnit p := sixthActualDense_numerator_isUnit K j
  change IsUnit a
  refine isUnit_of_mul_eq_one a (d * ↑hp.unit⁻¹) ?_
  calc
    _ = p * (↑hp.unit⁻¹ : OldUPrincipalV K) := by rw [← mul_assoc, h]
    _ = (↑hp.unit : OldUPrincipalV K) * ↑hp.unit⁻¹ :=
      congrArg (fun q => q * (↑hp.unit⁻¹ : OldUPrincipalV K)) hp.unit_spec.symm
    _ = 1 := by simp

/-- The alternate standard frame keeps or inverts each of the actual four
marked ratios on the reciprocal open. -/
def sixthActualAlternateDenseVar (flip : Fin 4 → Bool) (j : Fin 4) : OldUPrincipalV K :=
  if flip j = true then ↑(sixthActualDense_ratio_isUnit K j).unit⁻¹
  else oldUPrincipalVRead K (universalSixthGraphRatio K j)

def sixthActualAlternateDenseRead (flip : Fin 4 → Bool) :
    MvPolynomial (Fin 4) (OldUPrincipal K) →+* OldUPrincipalV K :=
  MvPolynomial.eval₂Hom (oldUPrincipalVRead K) (sixthActualAlternateDenseVar K flip)

abbrev SixthActualAlternateClosure (flip : Fin 4 → Bool) :=
  MvPolynomial (Fin 4) (OldUPrincipal K) ⧸ RingHom.ker (sixthActualAlternateDenseRead K flip)

private theorem sixthActualAlternateDenseRead_C (flip : Fin 4 → Bool) (x : OldUPrincipal K) :
    sixthActualAlternateDenseRead K flip (MvPolynomial.C x) = oldUPrincipalVRead K x :=
  MvPolynomial.eval₂Hom_C _ _ _

private theorem sixthActualAlternateDenseRead_X (flip : Fin 4 → Bool) (j : Fin 4) :
    sixthActualAlternateDenseRead K flip (MvPolynomial.X j) = sixthActualAlternateDenseVar K flip j :=
  MvPolynomial.eval₂Hom_X' _ _ _

/-- Any chart of the actual schematic dense cut in which a coordinate
is flipped lies in the basic open where that coordinate is invertible.
Consequently it already belongs to the chosen sixth projective frame. -/
theorem sixthActualAlternate_closure_flipped_isUnit (flip : Fin 4 → Bool) (j : Fin 4)
    (hj : flip j = true) :
    IsUnit (Ideal.Quotient.mk (RingHom.ker (sixthActualAlternateDenseRead K flip)) (MvPolynomial.X j)) := by
  let F := sixthActualAlternateDenseRead K flip
  let Q := Ideal.Quotient.mk (RingHom.ker F)
  let γ := universalSixthGraphRatio K j
  let a : MvPolynomial (Fin 4) (OldUPrincipal K) := MvPolynomial.C γ
  let b : MvPolynomial (Fin 4) (OldUPrincipal K) := MvPolynomial.X j
  have hF : F a * F b = 1 := by
    change F (MvPolynomial.C (universalSixthGraphRatio K j)) * F (MvPolynomial.X j) = 1
    rw [sixthActualAlternateDenseRead_C, sixthActualAlternateDenseRead_X,
      sixthActualAlternateDenseVar, if_pos hj]
    let u := (sixthActualDense_ratio_isUnit K j).unit
    calc
      _ = (↑u : OldUPrincipalV K) * ↑u⁻¹ :=
        congrArg (fun q => q * (↑u⁻¹ : OldUPrincipalV K))
          (sixthActualDense_ratio_isUnit K j).unit_spec.symm
      _ = 1 := by simp
  have hker : a * b - 1 ∈ RingHom.ker F := by
    apply RingHom.mem_ker.mpr
    rw [map_sub, map_mul, map_one, hF, sub_self]
  have hz : Q (a * b - 1) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hker
  have hQ : Q a * Q b = 1 := by
    simp only [map_sub, map_mul, map_one] at hz
    exact sub_eq_zero.mp hz
  exact isUnit_of_mul_eq_one (Q b) (Q a) ((mul_comm _ _).trans hQ)

#print axioms sixthActualDense_ratio_isUnit
#print axioms sixthActualAlternate_closure_flipped_isUnit

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
