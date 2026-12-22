import HigherReconstruction.DiagonalBRTVNativeGoodUpperStalkReduction31
import HigherReconstruction.DiagonalBRTVNativePerfectConeLocalization31

/-! The inclusion of the actual good upper cutoff compares the same
native cochain whenever its omitted positive tail is acyclic. In the
single-top-term case the hypothesis is precisely surjectivity of the
one incoming differential, not perfection or a categorical comparison. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory DiagonalTower
universe u v
variable {R : Type u} [CommRing R]

theorem nativeGoodUpperIncl_quasi31 (D : Cochain.{u,v} R) (a : ℤ)
    (above : ∀ (n : ℤ), a < n+1 → ∀ y : D.X (n+1), D.d (n+1) y = 0 →
      ∃ w : D.X n, D.d n w = y) : Quasi (nativeGoodUpperIncl31 D a) := by
  constructor
  · intro n y hy
    by_cases hn : n+1 ≤ a
    · let x : (nativeGoodUpperCochain31 D a).X (n+1) :=
        ⟨y, nativeGoodUpperSubmodule_mem_of_cycle31 D hn y hy⟩
      refine ⟨x, ?_, 0, ?_⟩
      · exact Subtype.ext hy
      · change y + D.d n 0 = y
        rw [map_zero, add_zero]
    · obtain ⟨w,hw⟩ := above n (lt_of_not_ge hn) y hy
      refine ⟨0, map_zero _, w, ?_⟩
      rw [map_zero, zero_add, hw]
  · rintro n x _ ⟨w,hw⟩
    by_cases hn : n+1 ≤ a
    · have hn' : n < a := by omega
      have hmem : w ∈ nativeGoodUpperSubmodule31 D a n := by
        simp only [nativeGoodUpperSubmodule31, if_pos hn', Submodule.mem_top]
      exact ⟨⟨w,hmem⟩, Subtype.ext hw⟩
    · letI := nativeGoodUpperCochain_above31 D (lt_of_not_ge hn)
      exact ⟨0, Subsingleton.elim _ _⟩

variable [IsNoetherianRing R]

theorem actualNativeGoodUpperCutTop_quasi31 (C : BoundedCoh R) (top : ℤ)
    (hgt : ∀ i : ℤ, top < i → Subsingleton (C.cochain.X i))
    (honto : Function.Surjective (C.cochain.d (top-1))) :
    (quasiIso R) (actualNativeGoodUpperBoundedIncl31 C (top-1)) := by
  change Quasi (nativeGoodUpperIncl31 C.cochain (top-1))
  apply nativeGoodUpperIncl_quasi31
  intro n hn y _
  by_cases he : n = top-1
  · subst n
    exact honto y
  · letI : Subsingleton (C.cochain.X (n+1)) := hgt _ (by omega)
    exact ⟨0, Subsingleton.elim _ _⟩

def actualNativeGoodUpperCutTopQAcIso31 (C : BoundedCoh R) (top : ℤ)
    (hgt : ∀ i : ℤ, top < i → Subsingleton (C.cochain.X i))
    (honto : Function.Surjective (C.cochain.d (top-1))) :
    (qAc R).obj (actualNativeGoodUpperBounded31 C (top-1)) ≅ (qAc R).obj C := by
  let f := actualNativeGoodUpperBoundedIncl31 C (top-1)
  letI : IsIso ((qAc R).map f) :=
    qAc_inverts f (actualNativeGoodUpperCutTop_quasi31 C top hgt honto)
  exact asIso ((qAc R).map f)

#print axioms nativeGoodUpperIncl_quasi31
#print axioms actualNativeGoodUpperCutTop_quasi31
#print axioms actualNativeGoodUpperCutTopQAcIso31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
