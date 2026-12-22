import HigherReconstruction.DiagonalBRTVNativeNegativeNatCutD31

/-! The canonical projection to the prescribed finite cap on natural rows.
It is the identity above the splice, the given projection at the splice,
and zero below it. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
universe u
variable {R : Type u} [CommRing R]
variable (T : ActualNativeNegativeNatRows31 R) (n : ℕ)
    (C : ActualNativeNegativeNatCap31 T n)
    (b : (T.term (n+1)).M →ₗ[R] C.extra.M)

def actualNativeNegativeNatCutProjection31 (j : ℕ) :
    (T.term j).M →ₗ[R] (actualNativeNegativeNatCutTerm31 T n C j).M :=
  if h : j ≤ n then
    actualNativeNegativeCohCast31 (actualNativeNegativeNatCutTerm_le31 T n C j h).symm
  else if e : j = n+1 then
    (actualNativeNegativeCohCast31 (actualNativeNegativeNatCutTerm_cap31 T n C j e).symm).comp
      (b.comp (actualNativeNegativeCohCast31 (congrArg T.term e)))
  else 0

theorem actualNativeNegativeNatCutProjection_le_read31 (j : ℕ) (h : j ≤ n)
    (x : (T.term j).M) :
    actualNativeNegativeCohCast31 (actualNativeNegativeNatCutTerm_le31 T n C j h)
      (actualNativeNegativeNatCutProjection31 T n C b j x) = x := by
  unfold actualNativeNegativeNatCutProjection31
  rw [dif_pos h]
  exact actualNativeNegativeCohCast_loop31 (actualNativeNegativeNatCutTerm_le31 T n C j h).symm x

theorem actualNativeNegativeNatCutProjection_cap_read31 (x : (T.term (n+1)).M) :
    actualNativeNegativeCohCast31 (actualNativeNegativeNatCutTerm_cap31 T n C (n+1) rfl)
      (actualNativeNegativeNatCutProjection31 T n C b (n+1) x) = b x := by
  have h : ¬ n+1 ≤ n := by omega
  unfold actualNativeNegativeNatCutProjection31
  rw [dif_neg h, dif_pos (rfl : n+1 = n+1)]
  exact actualNativeNegativeCohCast_loop31 (actualNativeNegativeNatCutTerm_cap31 T n C (n+1) rfl).symm (b x)

theorem actualNativeNegativeNatCutProjection_out31 (j : ℕ) (h : n+1 < j) :
    actualNativeNegativeNatCutProjection31 T n C b j = 0 := by
  have h₀ : ¬ j ≤ n := by omega
  have h₁ : j ≠ n+1 := by omega
  simp only [actualNativeNegativeNatCutProjection31, dif_neg h₀, dif_neg h₁]

#print axioms actualNativeNegativeNatCutProjection31
#print axioms actualNativeNegativeNatCutProjection_le_read31
#print axioms actualNativeNegativeNatCutProjection_cap_read31
#print axioms actualNativeNegativeNatCutProjection_out31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
