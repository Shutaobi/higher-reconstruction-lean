import HigherReconstruction.DiagonalBRTVNativeNegativeNatCutProjection31

/-! The two splice equations are enough for the same cap projection
to commute with the actual native natural-row differentials. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
universe u
variable {R : Type u} [CommRing R]
variable (T : ActualNativeNegativeNatRows31 R) (n : ℕ)
    (C : ActualNativeNegativeNatCap31 T n)
    (b : (T.term (n+1)).M →ₗ[R] C.extra.M)

theorem actualNativeNegativeNatCutProjection_comm31
    (hcap : ∀ x : (T.term (n+1)).M, C.into (b x) = T.d n x)
    (hbelow : ∀ x : (T.term (n+1+1)).M, b (T.d (n+1) x) = 0)
    (j : ℕ) (x : (T.term (j+1)).M) :
    actualNativeNegativeNatCutD31 T n C j
        (actualNativeNegativeNatCutProjection31 T n C b (j+1) x) =
      actualNativeNegativeNatCutProjection31 T n C b j (T.d j x) := by
  by_cases h : j < n
  · have hj : j ≤ n := by omega
    have hs : j+1 ≤ n := by omega
    apply actualNativeNegativeCohCast_injective31 (actualNativeNegativeNatCutTerm_le31 T n C j hj)
    calc
      _ = T.d j (actualNativeNegativeCohCast31 (actualNativeNegativeNatCutTerm_le31 T n C (j+1) hs)
            (actualNativeNegativeNatCutProjection31 T n C b (j+1) x)) :=
        actualNativeNegativeNatCutD_lt_read31 T n C j h _
      _ = T.d j x := congrArg (fun y => T.d j y)
        (actualNativeNegativeNatCutProjection_le_read31 T n C b (j+1) hs x)
      _ = _ := (actualNativeNegativeNatCutProjection_le_read31 T n C b j hj (T.d j x)).symm
  · by_cases e : j = n
    · subst j
      apply actualNativeNegativeCohCast_injective31
        (actualNativeNegativeNatCutTerm_le31 T n C n (le_refl n))
      calc
        _ = C.into (actualNativeNegativeCohCast31 (actualNativeNegativeNatCutTerm_cap31 T n C (n+1) rfl)
              (actualNativeNegativeNatCutProjection31 T n C b (n+1) x)) :=
          actualNativeNegativeNatCutD_cap_read31 T n C n rfl _
        _ = C.into (b x) := congrArg (fun y => C.into y)
          (actualNativeNegativeNatCutProjection_cap_read31 T n C b x)
        _ = T.d n x := hcap x
        _ = _ := (actualNativeNegativeNatCutProjection_le_read31 T n C b n (le_refl n) (T.d n x)).symm
    · have hout : n < j := by omega
      rw [actualNativeNegativeNatCutD_out31 T n C j hout, LinearMap.zero_apply]
      by_cases e' : j = n+1
      · subst j
        apply actualNativeNegativeCohCast_injective31
          (actualNativeNegativeNatCutTerm_cap31 T n C (n+1) rfl)
        calc
          _ = (0 : C.extra.M) := map_zero _
          _ = b (T.d (n+1) x) := (hbelow x).symm
          _ = _ := (actualNativeNegativeNatCutProjection_cap_read31 T n C b (T.d (n+1) x)).symm
      · rw [actualNativeNegativeNatCutProjection_out31 T n C b j (by omega), LinearMap.zero_apply]

#print axioms actualNativeNegativeNatCutProjection_comm31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
