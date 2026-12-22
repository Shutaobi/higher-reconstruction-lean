import D5GeoKMUniversalSixthActualOldVRestriction

/-! The reverse coordinates on the original old D(U P_v). The marked
b_i are read on the actual v side, V=U⁻¹, Ẑ=Y'−U². This leaf proves the
same H and product and cleared G readings, prior to descending C_u. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal
open scoped BigOperators
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance exactOldVChartRing : CommRing (OldVChart K) := Ideal.Quotient.commRing (oldVChartIdeal K)
local instance exactOldVChartModule : Module (OldVChart K) (OldVChart K) :=
  @Semiring.toModule (OldVChart K) (Ideal.Quotient.semiring (oldVChartIdeal K))
local instance exactOldVChartAction : DistribMulAction (OldVChart K) (OldVChart K) :=
  (exactOldVChartModule K).toDistribMulAction

abbrev OldVDenseU := Localization.Away (gCoeff K (MvPolynomial.X none))

def exactOldVDenseURead : OldVDense K →+* OldVDenseU K := algebraMap _ _

def exactOldVDenseUCartan : Cartan K →+* OldVDenseU K :=
  (exactOldVDenseURead K).comp (gCoeff K)

def exactOldVDenseU_U : OldVDenseU K := exactOldVDenseUCartan K (MvPolynomial.X none)
def exactOldVDenseU_V : OldVDenseU K :=
  IsLocalization.Away.invSelf (S := OldVDenseU K) (gCoeff K (MvPolynomial.X none))

theorem exactOldVDenseU_UV : exactOldVDenseU_U K * exactOldVDenseU_V K = 1 :=
  IsLocalization.Away.mul_invSelf (S := OldVDenseU K) (gCoeff K (MvPolynomial.X none))

def exactOldVDenseU_X : OldVDenseU K := exactOldVDenseURead K (gX K)
def exactOldVDenseU_Y : OldVDenseU K := exactOldVDenseURead K (gY K)
def exactOldVDenseU_Z : OldVDenseU K := exactOldVDenseU_Y K - exactOldVDenseU_U K ^ 2

private def exactOldVDenseUVar : OldUParam → OldVDenseU K
  | .v => exactOldVDenseU_V K
  | .z => exactOldVDenseU_Z K
  | .root j => exactOldVDenseUCartan K (MvPolynomial.X (some j))

def exactOldUBaseToVDenseU : OldUBase K →+* OldVDenseU K :=
  MvPolynomial.eval₂Hom ((exactOldVDenseUCartan K).comp MvPolynomial.C) (exactOldVDenseUVar K)

theorem exactOldUBaseToVDenseU_V : exactOldUBaseToVDenseU K (oldUV K) = exactOldVDenseU_V K :=
  MvPolynomial.eval₂Hom_X' _ _ _

theorem exactOldUBaseToVDenseU_Z : exactOldUBaseToVDenseU K (oldUZ K) = exactOldVDenseU_Z K :=
  MvPolynomial.eval₂Hom_X' _ _ _

theorem exactOldUBaseToVDenseU_root (j : Fin 5) :
    exactOldUBaseToVDenseU K (oldURoot K j) = exactOldVDenseUCartan K (MvPolynomial.X (some j)) :=
  MvPolynomial.eval₂Hom_X' _ _ _

theorem exactOldUBaseToVDenseU_lambda (j : Fin 5) :
    exactOldUBaseToVDenseU K (oldULambda K j) =
      exactOldVDenseU_V K * exactOldVDenseUCartan K (ell K j) := by
  rw [oldULambda, map_add, map_one, map_mul, exactOldUBaseToVDenseU_root, exactOldUBaseToVDenseU_V]
  rw [ell, map_add]
  let v₀ := exactOldVDenseU_V K
  let u₀ := exactOldVDenseU_U K
  let b₀ := exactOldVDenseUCartan K (MvPolynomial.X (some j))
  change 1 + b₀ * v₀ = v₀ * (u₀ + b₀)
  have huv : u₀ * v₀ = 1 := exactOldVDenseU_UV K
  calc
    _ = u₀ * v₀ + b₀ * v₀ := by rw [huv]
    _ = _ := by ring

theorem exactOldUBaseToVDenseU_Pu :
    exactOldUBaseToVDenseU K (oldUPu K) =
      exactOldVDenseU_V K ^ 5 * exactOldVDenseUCartan K (vProduct K) := by
  rw [oldUPu, map_prod, Fin.prod_univ_five, vProduct, headProduct]
  simp only [map_mul, exactOldUBaseToVDenseU_lambda]
  ring

theorem exactOldUBaseToVDenseU_H :
    exactOldUBaseToVDenseU K (oldUH K) = exactOldVDenseU_Y K * exactOldVDenseU_V K ^ 2 := by
  rw [oldUH, map_add, map_one, map_mul, map_pow, exactOldUBaseToVDenseU_V, exactOldUBaseToVDenseU_Z]
  let u₀ := exactOldVDenseU_U K
  let v₀ := exactOldVDenseU_V K
  let y₀ := exactOldVDenseU_Y K
  change 1 + v₀ ^ 2 * (y₀ - u₀ ^ 2) = y₀ * v₀ ^ 2
  have hvu : u₀ * v₀ = 1 := exactOldVDenseU_UV K
  calc
    _ = y₀ * v₀ ^ 2 + (1 - (u₀ * v₀) ^ 2) := by ring
    _ = _ := by rw [hvu, one_pow, sub_self, add_zero]

def exactOldVDenseU_Sigma (n : ℕ) : OldVDenseU K :=
  exactOldUBaseToVDenseU K (oldUSigma K n)

def exactOldVDenseU_G : OldVDenseU K :=
  (exactOldVDenseU_U K + exactOldVDenseU_Sigma K 1) *
      (exactOldVDenseU_Z K - exactOldVDenseU_U K ^ 2) -
    exactOldVDenseU_Sigma K 2 * exactOldVDenseU_U K - exactOldVDenseU_Sigma K 3

theorem exactOldUBaseToVDenseU_GCleared :
    exactOldUBaseToVDenseU K (oldUGCleared K) = exactOldVDenseU_V K ^ 3 * exactOldVDenseU_G K := by
  simp only [oldUGCleared, map_add, map_sub, map_mul, map_pow, map_one,
    exactOldUBaseToVDenseU_V, exactOldUBaseToVDenseU_Z]
  let v₀ := exactOldVDenseU_V K
  let u₀ := exactOldVDenseU_U K
  let z₀ := exactOldVDenseU_Z K
  let s₁ := exactOldVDenseU_Sigma K 1
  let s₂ := exactOldVDenseU_Sigma K 2
  let s₃ := exactOldVDenseU_Sigma K 3
  change (1 + s₁ * v₀) * (v₀ ^ 2 * z₀ - 1) - s₂ * v₀ ^ 2 - s₃ * v₀ ^ 3 =
    v₀ ^ 3 * ((u₀ + s₁) * (z₀ - u₀ ^ 2) - s₂ * u₀ - s₃)
  have hUV : u₀ * v₀ = 1 := exactOldVDenseU_UV K
  calc
    _ = (u₀ * v₀ + s₁ * v₀) * (v₀ ^ 2 * z₀ - (u₀ * v₀) ^ 2) -
        s₂ * (u₀ * v₀) * v₀ ^ 2 - s₃ * v₀ ^ 3 := by rw [hUV, one_pow, mul_one]
    _ = _ := by ring

#print axioms exactOldVDenseU_UV
#print axioms exactOldUBaseToVDenseU_V
#print axioms exactOldUBaseToVDenseU_root
#print axioms exactOldUBaseToVDenseU_Pu
#print axioms exactOldUBaseToVDenseU_H
#print axioms exactOldUBaseToVDenseU_GCleared

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
