import HigherReconstruction.DiagonalBRTVNativeNegativeNatCutRows31
import HigherReconstruction.DiagonalBRTVNativeNegativeNatCutHits31

/-! Exactness of the Nat cut. The only new exactness pair is the
actual predecessor with the cap inclusion; the final row uses the
actual monicity of that inclusion. No induced localization is used. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
universe u
variable {R : Type u} [CommRing R]
variable (T : ActualNativeNegativeNatRows31 R) (n : ℕ) (C : ActualNativeNegativeNatCap31 T n)

theorem actualNativeNegativeNatCutRows_exact31
    (hT : ∀ (j : ℕ) (x : (T.term (j+1)).M), T.d j x = 0 →
      ∃ y : (T.term (j+1+1)).M, T.d (j+1) y = x)
    (hCi : Function.Injective C.into)
    (hC : ∀ (j : ℕ) (e : j+1 = n) (x : (T.term (j+1)).M), T.d j x = 0 →
      ∃ y : C.extra.M, actualNativeNegativeCohCast31 (congrArg T.term e).symm (C.into y) = x)
    (j : ℕ) (x : ((actualNativeNegativeNatCutRows31 T n C).term (j+1)).M)
    (hx : (actualNativeNegativeNatCutRows31 T n C).d j x = 0) :
    ∃ y : ((actualNativeNegativeNatCutRows31 T n C).term (j+1+1)).M,
      (actualNativeNegativeNatCutRows31 T n C).d (j+1) y = x := by
  change actualNativeNegativeNatCutD31 T n C j x = 0 at hx
  change ∃ y : (actualNativeNegativeNatCutTerm31 T n C (j+1+1)).M,
    actualNativeNegativeNatCutD31 T n C (j+1) y = x
  by_cases hj : j < n
  · let e := actualNativeNegativeNatCutTerm_le31 T n C (j+1) (by omega : j+1 ≤ n)
    let x₀ := actualNativeNegativeCohCast31 e x
    have h0 : T.d j x₀ = 0 := by
      change T.d j (actualNativeNegativeCohCast31 e x) = 0
      rw [← actualNativeNegativeNatCutD_lt_read31 T n C j hj x, hx, map_zero]
    by_cases hl : j+1 < n
    · obtain ⟨y,hy⟩ := hT j x₀ h0
      exact actualNativeNegativeNatCutD_lt_hits31 T n C (j+1) hl x y hy
    · have he : j+1 = n := by omega
      obtain ⟨y,hy⟩ := hC j he x₀ h0
      exact actualNativeNegativeNatCutD_cap_hits31 T n C (j+1) he x y hy
  · by_cases he : j = n
    · have hx0 : x = 0 := actualNativeNegativeNatCutD_cap_injective31 T n C j he hCi
        (hx.trans (map_zero (actualNativeNegativeNatCutD31 T n C j)).symm)
      exact ⟨0, (map_zero _).trans hx0.symm⟩
    · have h : n+1 < j+1 := by omega
      have hx0 : x = 0 := by
        have hs : Subsingleton (actualNativeNegativeNatCutTerm31 T n C (j+1)).M := by
          rw [actualNativeNegativeNatCutTerm_out31 T n C (j+1) h]
          exact actualNativeNegativeNatZero_subsingleton31 R
        exact @Subsingleton.elim _ hs _ _
      exact ⟨0, (map_zero _).trans hx0.symm⟩

#print axioms actualNativeNegativeNatCutRows_exact31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
