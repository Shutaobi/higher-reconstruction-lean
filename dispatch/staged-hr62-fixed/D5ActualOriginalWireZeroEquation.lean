import HROriginalKMWireBase
import Mathlib.Tactic.Ring

/-! The algebraic fibre of the original wire at the marked
Cartan origin has the Katz--Morrison D5 equation in its old coordinates.
This is not the completion, nor the maximal-ideal scheme fibre. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open scoped BigOperators
universe u
variable (K : Type u) [Field K]

abbrev OriginalWireZeroCoeff := MvPolynomial Unit K

abbrev OriginalWireZeroRaw := MvPolynomial Bool (OriginalWireZeroCoeff K)

def originalWireZeroCoeffRead : HROriginalWireBase.Coeff K →+* OriginalWireZeroCoeff K :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun
    | none => MvPolynomial.X ()
    | some _ => 0)

def originalWireZeroRawRead : HROriginalWireBase.Raw K →+* OriginalWireZeroRaw K :=
  MvPolynomial.map (originalWireZeroCoeffRead K)

def originalWireZeroZ : OriginalWireZeroRaw K :=
  MvPolynomial.C (MvPolynomial.X ())

def originalWireZeroEquation : OriginalWireZeroRaw K :=
  (MvPolynomial.X false)^2 + originalWireZeroZ K * (MvPolynomial.X true)^2 -
    (originalWireZeroZ K)^4

theorem originalWireZeroCoeff_reads_z :
    originalWireZeroCoeffRead K (HROriginalWireBase.z K) = MvPolynomial.X () :=
  MvPolynomial.eval₂Hom_X' _ _ _

theorem originalWireZeroCoeff_kills_root (j : Fin 5) :
    originalWireZeroCoeffRead K (HROriginalWireBase.root K j) = 0 :=
  MvPolynomial.eval₂Hom_X' _ _ _

theorem originalWireZeroCoeff_kills_sigma (n : ℕ) (hn : 0 < n) :
    originalWireZeroCoeffRead K (HROriginalWireBase.sigma K n) = 0 := by
  rw [HROriginalWireBase.sigma, map_sum]
  apply Finset.sum_eq_zero
  intro I hI
  have hcard := (Finset.mem_powersetCard.mp hI).2
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (hcard.symm ▸ hn)
  rw [map_prod]
  exact Finset.prod_eq_zero hj (originalWireZeroCoeff_kills_root K j)

theorem originalWireZeroCoeff_reads_p :
    originalWireZeroCoeffRead K (HROriginalWireBase.p K) = (MvPolynomial.X ())^2 := by
  simp only [HROriginalWireBase.p, map_sub, map_add, map_mul, map_pow, originalWireZeroCoeff_reads_z,
    originalWireZeroCoeff_kills_sigma K 2 (by decide), originalWireZeroCoeff_kills_sigma K 4 (by decide),
    zero_mul, sub_zero, add_zero]

theorem originalWireZeroCoeff_reads_s :
    originalWireZeroCoeffRead K (HROriginalWireBase.s K) = 0 := by
  simp only [HROriginalWireBase.s, map_sub, map_mul, originalWireZeroCoeff_kills_sigma K 1 (by decide),
    originalWireZeroCoeff_kills_sigma K 3 (by decide), zero_mul, sub_zero]

theorem originalWireZeroRaw_reads_equation :
    originalWireZeroRawRead K (HROriginalWireBase.equation K) = originalWireZeroEquation K := by
  simp only [originalWireZeroRawRead, HROriginalWireBase.equation, HROriginalWireBase.x,
    HROriginalWireBase.y, map_add, map_sub, map_mul, MvPolynomial.map_C, MvPolynomial.map_X,
    originalWireZeroCoeff_reads_p, originalWireZeroCoeff_reads_s, originalWireZeroCoeff_reads_z,
    map_ofNat, originalWireZeroCoeff_kills_sigma K 5 (by decide), mul_zero, map_zero, sub_zero, add_zero,
    originalWireZeroEquation, originalWireZeroZ, map_pow]
  ring

#print axioms originalWireZeroCoeff_reads_z
#print axioms originalWireZeroCoeff_kills_root
#print axioms originalWireZeroCoeff_kills_sigma
#print axioms originalWireZeroCoeff_reads_p
#print axioms originalWireZeroCoeff_reads_s
#print axioms originalWireZeroRaw_reads_equation
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
