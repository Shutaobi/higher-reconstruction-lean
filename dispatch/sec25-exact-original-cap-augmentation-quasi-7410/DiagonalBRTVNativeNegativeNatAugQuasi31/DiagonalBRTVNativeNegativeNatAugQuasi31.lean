import HigherReconstruction.DiagonalBRTVNativeNegativeNatExact31
import HigherReconstruction.DiagonalBRTVNativeNegativeNatAug31

/-! An actual augmented native negative-row cochain is quasi to the same
native stalk under square, row exactness, and the two exact augmentation
conditions. No cone, roofing, or localization equivalence is presumed. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open DiagonalTower SYStalk
universe u
variable {R : Type u} [CommRing R]
variable (T : ActualNativeNegativeNatRows31 R) (M : Coh R)
variable (b : (T.term 0).M →ₗ[R] M.M) (hb : ∀ x : (T.term 1).M, b (T.d 0 x) = 0)

theorem actualNativeNegativeNatAug_quasi31
    (hs : Function.Surjective b)
    (hk : ∀ x : (T.term 0).M, b x = 0 → ∃ y : (T.term 1).M, T.d 0 y = x)
    (hT : ∀ (j : ℕ) (x : (T.term (j+1)).M), T.d j x = 0 →
      ∃ y : (T.term (j+1+1)).M, T.d (j+1) y = x) :
    Quasi (actualNativeNegativeNatAug31 T M b hb) := by
  constructor
  · intro i y _
    by_cases h : i+1 = 0
    · have e : i = Int.negSucc 0 := by omega
      subst i
      obtain ⟨x,hx⟩ := hs (show M.M from y)
      refine ⟨x, ?_, 0, ?_⟩
      · rfl
      · change b x + 0 = y
        exact (add_zero _).trans hx
    · have hy : y = 0 := @Subsingleton.elim _ (StalkComplex.nonzero_degree_trivial M (i+1) h) _ _
      exact ⟨0, map_zero _, 0, by simp only [map_zero, zero_add, hy]⟩
  · rintro i x hx ⟨w, hw⟩
    by_cases h : i+1 = 0
    · have e : i = Int.negSucc 0 := by omega
      subst i
      change 0 = b x at hw
      obtain ⟨y,hy⟩ := hk x hw.symm
      exact ⟨y, (actualNativeNegativeNatD_minusOne_apply31 T y).trans hy⟩
    · by_cases hp : 0 < i+1
      · have hx0 : x = 0 := @Subsingleton.elim _ (actualNativeNegativeNatCochain_posSubsingleton31 T (i+1) hp) _ _
        exact ⟨0, (map_zero _).trans hx0.symm⟩
      · exact actualNativeNegativeNat_exactAtNeg31 T hT i (by omega) x hx

#print axioms actualNativeNegativeNatAug_quasi31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
