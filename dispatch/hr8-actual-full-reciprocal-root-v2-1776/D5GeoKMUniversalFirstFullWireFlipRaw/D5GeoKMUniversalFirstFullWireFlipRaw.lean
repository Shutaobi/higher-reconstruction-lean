import D5GeoKMUniversalFirstActualVCutForward

/-!
Full original first-projective reciprocal overlap. These raw maps replace
only the ratio U or V by its actual inverse, and preserve the unprimed
X̂,Ŷ,Ẑ, each ordered root and every ground scalar. The two equations
of either wire cut become the other equations wherever this ratio is a
unit. No factor P_u, P_v, or H is inverted or assumed a unit.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open scoped BigOperators
universe u v
variable (K : Type u) [Field K]
variable {R : Type v} [CommRing R]

def firstFullWireRatio : FirstUProduct K := MvPolynomial.C (oldUV K)

private def firstFullWireFlipCoeffVar (f : FirstUProduct K →+* R) (inverseRatio : R) :
    OldUParam → R
  | .v => inverseRatio
  | .z => f (MvPolynomial.C (oldUZ K))
  | .root j => f (MvPolynomial.C (oldURoot K j))

def firstFullWireFlipCoeff (f : FirstUProduct K →+* R) (inverseRatio : R) : OldUBase K →+* R :=
  MvPolynomial.eval₂Hom ((f.comp MvPolynomial.C).comp MvPolynomial.C)
    (firstFullWireFlipCoeffVar K f inverseRatio)

def firstFullWireFlipRaw (f : FirstUProduct K →+* R) (inverseRatio : R) : FirstUProduct K →+* R :=
  MvPolynomial.eval₂Hom (firstFullWireFlipCoeff K f inverseRatio)
    (fun j => f (MvPolynomial.X j))

private theorem firstFullWireFlipCoeff_scalar (f : FirstUProduct K →+* R) (i : R) (a : K) :
    firstFullWireFlipCoeff K f i (MvPolynomial.C a) =
      f (MvPolynomial.C (MvPolynomial.C a)) := MvPolynomial.eval₂Hom_C _ _ _

private theorem firstFullWireFlipCoeff_ratio (f : FirstUProduct K →+* R) (i : R) :
    firstFullWireFlipCoeff K f i (oldUV K) = i := MvPolynomial.eval₂Hom_X' _ _ _

private theorem firstFullWireFlipCoeff_Z (f : FirstUProduct K →+* R) (i : R) :
    firstFullWireFlipCoeff K f i (oldUZ K) = f (MvPolynomial.C (oldUZ K)) :=
  MvPolynomial.eval₂Hom_X' _ _ _

private theorem firstFullWireFlipCoeff_root (f : FirstUProduct K →+* R) (i : R) (j : Fin 5) :
    firstFullWireFlipCoeff K f i (oldURoot K j) = f (MvPolynomial.C (oldURoot K j)) :=
  MvPolynomial.eval₂Hom_X' _ _ _

private theorem firstFullWireFlipCoeff_sigma (f : FirstUProduct K →+* R) (i : R) (n : ℕ) :
    firstFullWireFlipCoeff K f i (oldUSigma K n) = f (MvPolynomial.C (oldUSigma K n)) := by
  change firstFullWireFlipCoeff K f i (oldUSigma K n) = (f.comp MvPolynomial.C) (oldUSigma K n)
  simp only [oldUSigma, map_sum, map_prod]
  apply Finset.sum_congr rfl
  intro J _
  apply Finset.prod_congr rfl
  intro j _
  exact firstFullWireFlipCoeff_root K f i j

private theorem firstFullWireFlipCoeff_P (f : FirstUProduct K →+* R) (i : R) :
    firstFullWireFlipCoeff K f i (oldUP K) = f (MvPolynomial.C (oldUP K)) := by
  change firstFullWireFlipCoeff K f i (oldUP K) = (f.comp MvPolynomial.C) (oldUP K)
  simp only [oldUP, map_add, map_sub, map_mul, map_pow, firstFullWireFlipCoeff_Z, firstFullWireFlipCoeff_sigma,
    RingHom.comp_apply]

private theorem firstFullWireFlipCoeff_S (f : FirstUProduct K →+* R) (i : R) :
    firstFullWireFlipCoeff K f i (oldUS K) = f (MvPolynomial.C (oldUS K)) := by
  change firstFullWireFlipCoeff K f i (oldUS K) = (f.comp MvPolynomial.C) (oldUS K)
  simp only [oldUS, map_sub, map_mul, firstFullWireFlipCoeff_Z, firstFullWireFlipCoeff_sigma,
    RingHom.comp_apply]

private theorem firstFullWireFlipRaw_C (f : FirstUProduct K →+* R) (i : R) (x : OldUBase K) :
    firstFullWireFlipRaw K f i (MvPolynomial.C x) = firstFullWireFlipCoeff K f i x :=
  MvPolynomial.eval₂Hom_C _ _ _

theorem firstFullWireFlipRaw_scalar (f : FirstUProduct K →+* R) (i : R) (a : K) :
    firstFullWireFlipRaw K f i (MvPolynomial.C (MvPolynomial.C a)) =
      f (MvPolynomial.C (MvPolynomial.C a)) :=
  (firstFullWireFlipRaw_C K f i _).trans (firstFullWireFlipCoeff_scalar K f i a)
theorem firstFullWireFlipRaw_ratio (f : FirstUProduct K →+* R) (i : R) :
    firstFullWireFlipRaw K f i (firstFullWireRatio K) = i :=
  (firstFullWireFlipRaw_C K f i _).trans (firstFullWireFlipCoeff_ratio K f i)
theorem firstFullWireFlipRaw_Z (f : FirstUProduct K →+* R) (i : R) :
    firstFullWireFlipRaw K f i (MvPolynomial.C (oldUZ K)) = f (MvPolynomial.C (oldUZ K)) :=
  (firstFullWireFlipRaw_C K f i _).trans (firstFullWireFlipCoeff_Z K f i)
theorem firstFullWireFlipRaw_root (f : FirstUProduct K →+* R) (i : R) (j : Fin 5) :
    firstFullWireFlipRaw K f i (MvPolynomial.C (oldURoot K j)) = f (MvPolynomial.C (oldURoot K j)) :=
  (firstFullWireFlipRaw_C K f i _).trans (firstFullWireFlipCoeff_root K f i j)
theorem firstFullWireFlipRaw_X (f : FirstUProduct K →+* R) (i : R) (j : Bool) :
    firstFullWireFlipRaw K f i (MvPolynomial.X j) = f (MvPolynomial.X j) :=
  MvPolynomial.eval₂Hom_X' _ _ _

theorem firstFullWireFlipRaw_A (f : FirstUProduct K →+* R) (i : R) :
    firstFullWireFlipRaw K f i (firstUProdA K) = f (firstUProdA K) := by
  simp only [firstUProdA, firstUProdX, map_sub, firstFullWireFlipRaw_X,
    firstFullWireFlipRaw_C, firstFullWireFlipCoeff_P]

private theorem firstFullWireFlipRaw_B (f : FirstUProduct K →+* R) (i : R) :
    firstFullWireFlipRaw K f i (firstUProdB K) = f (firstUProdB K) := by
  simp only [firstUProdB, firstUProdY, map_sub, firstFullWireFlipRaw_X,
    firstFullWireFlipRaw_C, firstFullWireFlipCoeff_S]

private theorem firstFullWireFlipRaw_innerC (f : FirstUProduct K →+* R) (i : R) :
    firstFullWireFlipRaw K f i (firstUProdC K) = f (firstUProdC K) := by
  simp only [firstUProdC, firstUProdX, map_add, firstFullWireFlipRaw_X,
    firstFullWireFlipRaw_C, firstFullWireFlipCoeff_P]

private theorem firstFullWireFlipRaw_D (f : FirstUProduct K →+* R) (i : R) :
    firstFullWireFlipRaw K f i (firstUProdD K) = f (firstUProdD K) := by
  simp only [firstUProdD, firstUProdY, map_mul, map_add, map_ofNat, firstFullWireFlipRaw_X,
    firstFullWireFlipRaw_C, firstFullWireFlipCoeff_Z, firstFullWireFlipCoeff_S,
    firstFullWireFlipCoeff_sigma]

private theorem firstWireFlip_linearMinus {S : Type v} [CommRing S] (u v a b : S)
    (huv : u * v = 1) (h : a - u * b = 0) : b - v * a = 0 := by
  have hvu := (mul_comm v u).trans huv
  rw [sub_eq_zero.mp h, ← mul_assoc, hvu, one_mul, sub_self]

private theorem firstWireFlip_linearPlus {S : Type v} [CommRing S] (u v c d : S)
    (huv : u * v = 1) (h : u * c + d = 0) : c + v * d = 0 := by
  have hvu := (mul_comm v u).trans huv
  calc
    c + v * d = v * (u * c + d) := by rw [mul_add, ← mul_assoc, hvu, one_mul]
    _ = 0 := by rw [h, mul_zero]

theorem firstFullWireFlip_U_kills (f : FirstUProduct K →+* R) (i : R)
    (hi : f (firstFullWireRatio K) * i = 1)
    (ha : f (firstVProdWireA K) = 0) (hd : f (firstVProdWireD K) = 0) :
    firstUProdWireIdeal K ≤ RingHom.ker (firstFullWireFlipRaw K f i) := by
  change (Ideal.span ({firstUProdWireB K, firstUProdWireC K} : Set (FirstUProduct K))) ≤ _
  apply Ideal.span_le.mpr
  intro a ha'
  rcases Set.mem_insert_iff.mp ha' with h | h
  · rw [h]
    apply RingHom.mem_ker.mpr
    have hh : f (firstUProdA K) - f (firstFullWireRatio K) * f (firstUProdB K) = 0 := by
      simpa only [firstVProdWireA, firstFullWireRatio, map_sub, map_mul] using ha
    change firstFullWireFlipRaw K f i (firstUProdB K - firstFullWireRatio K * firstUProdA K) = 0
    rw [map_sub, map_mul, firstFullWireFlipRaw_B, firstFullWireFlipRaw_ratio, firstFullWireFlipRaw_A]
    exact firstWireFlip_linearMinus _ _ _ _ hi hh
  · rw [Set.mem_singleton_iff.mp h]
    apply RingHom.mem_ker.mpr
    have hh : f (firstFullWireRatio K) * f (firstUProdC K) + f (firstUProdD K) = 0 := by
      simpa only [firstVProdWireD, firstFullWireRatio, map_add, map_mul] using hd
    change firstFullWireFlipRaw K f i (firstUProdC K + firstFullWireRatio K * firstUProdD K) = 0
    rw [map_add, map_mul, firstFullWireFlipRaw_innerC, firstFullWireFlipRaw_ratio, firstFullWireFlipRaw_D]
    exact firstWireFlip_linearPlus _ _ _ _ hi hh

theorem firstFullWireFlip_V_kills (f : FirstUProduct K →+* R) (i : R)
    (hi : f (firstFullWireRatio K) * i = 1)
    (hb : f (firstUProdWireB K) = 0) (hc : f (firstUProdWireC K) = 0) :
    firstVProdWireIdeal K ≤ RingHom.ker (firstFullWireFlipRaw K f i) := by
  change (Ideal.span ({firstVProdWireA K, firstVProdWireD K} : Set (FirstUProduct K))) ≤ _
  apply Ideal.span_le.mpr
  intro a ha'
  rcases Set.mem_insert_iff.mp ha' with h | h
  · rw [h]
    apply RingHom.mem_ker.mpr
    have hh : f (firstUProdB K) - f (firstFullWireRatio K) * f (firstUProdA K) = 0 := by
      simpa only [firstUProdWireB, firstFullWireRatio, map_sub, map_mul] using hb
    change firstFullWireFlipRaw K f i (firstUProdA K - firstFullWireRatio K * firstUProdB K) = 0
    rw [map_sub, map_mul, firstFullWireFlipRaw_A, firstFullWireFlipRaw_ratio, firstFullWireFlipRaw_B]
    exact firstWireFlip_linearMinus _ _ _ _ hi hh
  · rw [Set.mem_singleton_iff.mp h]
    apply RingHom.mem_ker.mpr
    have hh : f (firstFullWireRatio K) * f (firstUProdD K) + f (firstUProdC K) = 0 := by
      simpa only [firstUProdWireC, firstFullWireRatio, map_add, map_mul, add_comm] using hc
    change firstFullWireFlipRaw K f i (firstFullWireRatio K * firstUProdC K + firstUProdD K) = 0
    rw [map_add, map_mul, firstFullWireFlipRaw_ratio, firstFullWireFlipRaw_innerC, firstFullWireFlipRaw_D,
      add_comm]
    exact firstWireFlip_linearPlus _ _ _ _ hi hh

#print axioms firstFullWireFlipRaw_scalar
#print axioms firstFullWireFlipRaw_ratio
#print axioms firstFullWireFlipRaw_Z
#print axioms firstFullWireFlipRaw_root
#print axioms firstFullWireFlipRaw_X
#print axioms firstFullWireFlipRaw_A
#print axioms firstFullWireFlip_U_kills
#print axioms firstFullWireFlip_V_kills

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
