import D5GeoActualCartanWireRawCoordinates
import HROriginalKMFiveRootPolynomial
import HigherReconstruction.D5GeoFunctorial
import Mathlib.Tactic.Ring

/-! The exact universal Wire determinant, in its original marked
coordinates, is minus the actual universal Cartan polynomial. The
previously verified five-root polynomial identity is used unchanged. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Weyl.HROriginalWireCartan
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMFiveRootPolynomial
universe u
variable (K : Type u) [Field K]

theorem wireCartanCoeff_sigma (n : ℕ) :
    wireCartanCoeff K (HROriginalWireBase.sigma K n) = sigmaFive (wireCartanMarks K) n := by
  simp only [HROriginalWireBase.sigma, sigmaFive, map_sum, map_prod, wireCartanCoeff_root]

private theorem wireCartanCoeff_p :
    wireCartanCoeff K (HROriginalWireBase.p K) =
      (MvPolynomial.X 1 : CartanAmbient K)^2 + sigmaFive (wireCartanMarks K) 2 * MvPolynomial.X 1
      + sigmaFive (wireCartanMarks K) 4 := by
  simp only [HROriginalWireBase.p, map_sub, map_add, map_pow, map_mul, wireCartanCoeff_z, wireCartanCoeff_sigma]
  ring

private theorem wireCartanCoeff_s :
    wireCartanCoeff K (HROriginalWireBase.s K) =
      -(sigmaFive (wireCartanMarks K) 1 * MvPolynomial.X 1 + sigmaFive (wireCartanMarks K) 3) := by
  simp only [HROriginalWireBase.s, map_sub, map_mul, wireCartanCoeff_z, wireCartanCoeff_sigma]
  ring

theorem wireCartanGround_sq (i : K) (hi : i^2 = -1) : wireCartanGround K i ^ 2 = -1 := by
  rw [← map_pow, hi, map_neg, map_one]

theorem cartanWireGround_sq (i : K) (hi : i^2 = -1) : cartanWireGround K i ^ 2 = -1 := by
  rw [← map_pow, hi, map_neg, map_one]

theorem wireCartanRaw_equation (i : K) (hi : i^2 = -1) :
    wireCartanRaw K i (HROriginalWireBase.equation K) = -actualCartanUniversalEquation K := by
  let x : CartanAmbient K := MvPolynomial.X 0
  let y : CartanAmbient K := MvPolynomial.X 1
  let z : CartanAmbient K := MvPolynomial.X 2
  let b := wireCartanMarks K
  let p := y^2 + sigmaFive b 2 * y + sigmaFive b 4
  let q := sigmaFive b 1 * y + sigmaFive b 3
  let e := sigmaFive b 5
  have hy : y ≠ 0 := MvPolynomial.X_ne_zero (1 : Fin 3)
  have hsx : (wireCartanGround K i * x)^2 = -x^2 := by
    rw [mul_pow, wireCartanGround_sq K i hi]
    ring
  have hg : (familyG b).eval y = p^2 - y * q^2 - 2 * e * q :=
    exactFiveRoot_divided b y hy
  have hpoly : (familyG (actualCartanUniversalRoot K)).eval₂
      (MvPolynomial.C : ActualCartanParameterRing K →+* CartanAmbient K) y = (familyG b).eval y := by
    change (familyG (actualCartanUniversalRoot K)).eval₂
      (MvPolynomial.C : ActualCartanParameterRing K →+* CartanAmbient K) y =
        (familyG ((MvPolynomial.C : ActualCartanParameterRing K →+* CartanAmbient K) ∘
          actualCartanUniversalRoot K)).eval y
    rw [← map_G (MvPolynomial.C : ActualCartanParameterRing K →+* CartanAmbient K)
      (actualCartanUniversalRoot K), Polynomial.eval_map]
  have hp : (MvPolynomial.C : ActualCartanParameterRing K →+* CartanAmbient K)
      (orbitProduct (actualCartanUniversalRoot K)) = e := by
    change (MvPolynomial.C : ActualCartanParameterRing K →+* CartanAmbient K)
      (orbitProduct (actualCartanUniversalRoot K)) = sigmaFive b 5
    rw [sigmaFive_product]
    simp only [orbitProduct, map_prod, b, wireCartanMarks]
  have hH : actualCartanUniversalEquation K =
      x^2 + y * z^2 + 2 * e * z + (p^2 - y * q^2 - 2 * e * q) := by
    change x^2 + y * z^2 + MvPolynomial.C (2 * orbitProduct (actualCartanUniversalRoot K)) * z +
      (familyG (actualCartanUniversalRoot K)).eval₂ MvPolynomial.C y = _
    rw [map_mul, map_ofNat, hp, hpoly, hg]
  rw [hH]
  simp only [HROriginalWireBase.equation, map_add, map_sub, map_mul, map_ofNat,
    wireCartanRaw_X, wireCartanRaw_Y, wireCartanRaw_C, wireCartanCoeff_p,
    wireCartanCoeff_s, wireCartanCoeff_z, wireCartanCoeff_sigma]
  change (wireCartanGround K i * x - p) * (wireCartanGround K i * x + p) +
    (-z - -q) * ((-y) * (-z + -q) + 2 * e) = _
  calc
    _ = (wireCartanGround K i * x)^2 - p^2 + (-z - -q) * ((-y) * (-z + -q) + 2 * e) := by ring
    _ = _ := by rw [hsx]; ring

#print axioms wireCartanCoeff_sigma
#print axioms wireCartanRaw_equation
#print axioms wireCartanGround_sq
#print axioms cartanWireGround_sq
end HigherReconstruction.D5Contact.Formal.Geometry.Weyl.HROriginalWireCartan
