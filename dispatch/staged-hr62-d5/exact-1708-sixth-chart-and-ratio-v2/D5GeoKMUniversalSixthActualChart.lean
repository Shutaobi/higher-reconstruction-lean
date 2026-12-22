import D5GeoKMUniversalSixthActualPolynomial
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! C_u after eliminating the original B by B=VA: not a new
two-variable model or a quotient of the v chart. On C_u the cleared
old X' satisfies H·(V⁴A+2G_clear)=-2P_u before inverting anything.
Hence the H-coordinate of the actual fourth pair is a unit on all
of the universal D(P_u) in characteristic zero. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open Polynomial (C X)
universe u
variable (K : Type u) [Field K]

def oldURelation : Polynomial (OldUBase K) :=
  X * C (oldUH K) + C (2 * (oldUP K + oldUV K * oldUQ K))

def oldUIdeal : Ideal (Polynomial (OldUBase K)) :=
  Ideal.span {oldURelation K}

abbrev OldUChart := Polynomial (OldUBase K) ⧸ oldUIdeal K

def oldUMk : Polynomial (OldUBase K) →+* OldUChart K := Ideal.Quotient.mk (oldUIdeal K)
def oldUCoeff : OldUBase K →+* OldUChart K := (oldUMk K).comp C
def oldUA : OldUChart K := oldUMk K X

theorem actual_oldU_rel :
    oldUA K * oldUCoeff K (oldUH K) + oldUCoeff K (2 * (oldUP K + oldUV K * oldUQ K)) = 0 := by
  change oldUMk K X * oldUMk K (C (oldUH K)) +
    oldUMk K (C (2 * (oldUP K + oldUV K * oldUQ K))) = 0
  rw [← map_mul, ← map_add]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton (oldURelation K)))

def oldU_XCleared : OldUChart K :=
  oldUCoeff K (oldUV K) ^ 4 * oldUA K + 2 * oldUCoeff K (oldUGCleared K)

theorem actual_oldU_H_mul_XCleared :
    oldUCoeff K (oldUH K) * oldU_XCleared K + 2 * oldUCoeff K (oldUPu K) = 0 := by
  let a := oldUA K
  let v := oldUCoeff K (oldUV K)
  let h := oldUCoeff K (oldUH K)
  let p := oldUCoeff K (oldUP K)
  let q := oldUCoeff K (oldUQ K)
  let g := oldUCoeff K (oldUGCleared K)
  let pu := oldUCoeff K (oldUPu K)
  change h * (v ^ 4 * a + 2 * g) + 2 * pu = 0
  have ha : a * h + 2 * (p + v * q) = 0 := by
    simpa only [map_mul, map_add, map_ofNat] using actual_oldU_rel K
  have hg : h * (2 * g) + 2 * pu = 2 * v ^ 4 * (p + v * q) := by
    have ht := congrArg (oldUCoeff K) (oldUH_cleared_polynomial K)
    simpa only [map_mul, map_add, map_pow, map_ofNat] using ht
  calc
    _ = v ^ 4 * (a * h) + (h * (2 * g) + 2 * pu) := by ring
    _ = v ^ 4 * (a * h + 2 * (p + v * q)) := by
      rw [hg]
      ring
    _ = 0 := by rw [ha, mul_zero]

abbrev OldUPrincipal := Localization.Away (oldUCoeff K (oldUPu K))
def oldUPrincipalRead : OldUChart K →+* OldUPrincipal K := algebraMap _ _

variable [CharZero K]

theorem actual_oldU_H_unit_on_universal_Pu :
    IsUnit (oldUPrincipalRead K (oldUCoeff K (oldUH K))) := by
  let h := oldUPrincipalRead K (oldUCoeff K (oldUH K))
  let x := oldUPrincipalRead K (oldU_XCleared K)
  let p := oldUPrincipalRead K (oldUCoeff K (oldUPu K))
  let k : K →+* OldUPrincipal K :=
    (oldUPrincipalRead K).comp ((oldUCoeff K).comp MvPolynomial.C)
  have h0 : h * x + 2 * p = 0 := by
    have hh := congrArg (oldUPrincipalRead K) (actual_oldU_H_mul_XCleared K)
    simpa only [map_add, map_mul, map_ofNat, map_zero] using hh
  have h1 : h * x = -(2 * p) := by
    calc
      _ = (h * x + 2 * p) - 2 * p := by ring
      _ = _ := by rw [h0, zero_sub]
  have pU : IsUnit p := IsLocalization.Away.algebraMap_isUnit
    (S := OldUPrincipal K) (oldUCoeff K (oldUPu K))
  have tU : IsUnit (2 : OldUPrincipal K) := by
    simpa only [map_ofNat] using IsUnit.map k (isUnit_iff_ne_zero.mpr (by norm_num : (2 : K) ≠ 0))
  have hU : IsUnit (h * x) := by
    rw [h1]
    exact (tU.mul pU).neg
  exact isUnit_of_mul_isUnit_left hU

#print axioms actual_oldU_rel
#print axioms actual_oldU_H_mul_XCleared
#print axioms actual_oldU_H_unit_on_universal_Pu

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
