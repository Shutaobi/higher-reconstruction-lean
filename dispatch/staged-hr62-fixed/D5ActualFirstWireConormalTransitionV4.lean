import D5GeoKMUniversalFirstFullWireFlipRaw
import Mathlib.Tactic.Ring

/-! Exact transition of the two original first incidence
equations in the ambient ring BEFORE their quotient. A reciprocal
change of ratio takes the original (A−UB, UC+D) to the literal
diagonal rescalings of the same pair (B−VA,C+VD). -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open scoped BigOperators
universe u v
variable (K : Type u) [Field K] [CharZero K]
variable {R : Type v} [CommRing R]
variable (f : FirstUProduct K →+* R) (i : R)

omit [CharZero K] in
private theorem actualFirstWireFlip_sigma (n : ℕ) :
    firstFullWireFlipRaw K f i (MvPolynomial.C (oldUSigma K n)) =
      f (MvPolynomial.C (oldUSigma K n)) := by
  let g := (firstFullWireFlipRaw K f i).comp MvPolynomial.C
  let h := f.comp MvPolynomial.C
  change g (oldUSigma K n) = h (oldUSigma K n)
  simp only [oldUSigma, map_sum, map_prod]
  apply Finset.sum_congr rfl
  intro J _
  apply Finset.prod_congr rfl
  intro j _
  exact firstFullWireFlipRaw_root K f i j

omit [CharZero K] in
private theorem actualFirstWireFlip_oldP :
    firstFullWireFlipRaw K f i (MvPolynomial.C (oldUP K)) =
      f (MvPolynomial.C (oldUP K)) := by
  let g := (firstFullWireFlipRaw K f i).comp MvPolynomial.C
  let h := f.comp MvPolynomial.C
  change g (oldUP K) = h (oldUP K)
  simp only [oldUP, map_add, map_sub, map_mul, map_pow]
  change g (oldUZ K) ^ 2 -
    g (oldUSigma K 2) * g (oldUZ K) + g (oldUSigma K 4) =
    h (oldUZ K) ^ 2 - h (oldUSigma K 2) * h (oldUZ K) + h (oldUSigma K 4)
  rw [show g (oldUSigma K 2) = h (oldUSigma K 2) from actualFirstWireFlip_sigma K f i 2,
    show g (oldUSigma K 4) = h (oldUSigma K 4) from actualFirstWireFlip_sigma K f i 4,
    show g (oldUZ K) = h (oldUZ K) from firstFullWireFlipRaw_Z K f i]

omit [CharZero K] in
private theorem actualFirstWireFlip_oldS :
    firstFullWireFlipRaw K f i (MvPolynomial.C (oldUS K)) =
      f (MvPolynomial.C (oldUS K)) := by
  let g := (firstFullWireFlipRaw K f i).comp MvPolynomial.C
  let h := f.comp MvPolynomial.C
  change g (oldUS K) = h (oldUS K)
  simp only [oldUS, map_sub, map_mul]
  rw [show g (oldUSigma K 1) = h (oldUSigma K 1) from actualFirstWireFlip_sigma K f i 1,
    show g (oldUSigma K 3) = h (oldUSigma K 3) from actualFirstWireFlip_sigma K f i 3,
    show g (oldUZ K) = h (oldUZ K) from firstFullWireFlipRaw_Z K f i]

omit [CharZero K] in
private theorem actualFirstWireFlip_B :
    firstFullWireFlipRaw K f i (firstUProdB K) = f (firstUProdB K) := by
  simp only [firstUProdB, firstUProdY, map_sub, firstFullWireFlipRaw_X, actualFirstWireFlip_oldS]

omit [CharZero K] in
private theorem actualFirstWireFlip_C :
    firstFullWireFlipRaw K f i (firstUProdC K) = f (firstUProdC K) := by
  simp only [firstUProdC, firstUProdX, map_add, firstFullWireFlipRaw_X, actualFirstWireFlip_oldP]

omit [CharZero K] in
private theorem actualFirstWireFlip_D :
    firstFullWireFlipRaw K f i (firstUProdD K) = f (firstUProdD K) := by
  simp only [firstUProdD, firstUProdY, map_mul, map_add, map_ofNat,
    firstFullWireFlipRaw_X, firstFullWireFlipRaw_Z, actualFirstWireFlip_oldS, actualFirstWireFlip_sigma]

theorem actualFirstWireFlip_conormal_minus (h : f (firstFullWireRatio K) * i = 1) :
    firstFullWireFlipRaw K f i (firstVProdWireA K) = -i * f (firstUProdWireB K) := by
  change firstFullWireFlipRaw K f i (firstUProdA K - firstFullWireRatio K * firstUProdB K) =
    -i * f (firstUProdB K - firstFullWireRatio K * firstUProdA K)
  simp only [map_sub, map_mul, firstFullWireFlipRaw_A, firstFullWireFlipRaw_ratio, actualFirstWireFlip_B]
  have hi : i * f (firstFullWireRatio K) = 1 := (mul_comm _ _).trans h
  calc
    _ = (i * f (firstFullWireRatio K)) * f (firstUProdA K) - i * f (firstUProdB K) := by rw [hi, one_mul]
    _ = _ := by ring

theorem actualFirstWireFlip_conormal_plus (h : f (firstFullWireRatio K) * i = 1) :
    firstFullWireFlipRaw K f i (firstVProdWireD K) = i * f (firstUProdWireC K) := by
  change firstFullWireFlipRaw K f i (firstFullWireRatio K * firstUProdC K + firstUProdD K) =
    i * f (firstUProdC K + firstFullWireRatio K * firstUProdD K)
  simp only [map_add, map_mul, firstFullWireFlipRaw_ratio, actualFirstWireFlip_C, actualFirstWireFlip_D]
  have hi : i * f (firstFullWireRatio K) = 1 := (mul_comm _ _).trans h
  calc
    _ = i * f (firstUProdC K) + (i * f (firstFullWireRatio K)) * f (firstUProdD K) := by rw [hi, one_mul]
    _ = _ := by ring

#print axioms actualFirstWireFlip_conormal_minus
#print axioms actualFirstWireFlip_conormal_plus
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
