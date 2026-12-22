import HigherReconstruction.DiagonalTowerComplex

/-! Extend an actual cochain map by zero across a lower splice at L,
when the original target is zero through degree L. The given upper
comparison is kept at every retained row; no roof is changed. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open DiagonalTower
universe u
variable {R : Type u} [CommRing R]

structure ActualNativeCochainUpperCutCompare31 (A B : Cochain.{u,u} R) (L : ℤ) where
  move : ∀ (i : ℤ) (_ : L ≤ i), A.X i →ₗ[R] B.X i
  comm : ∀ (i : ℤ) (h : L ≤ i) (x : A.X i),
    B.d i (move i h x) = move (i+1) (by omega) (A.d i x)

variable {A B U : Cochain.{u,u} R} {L : ℤ}

def actualNativeCochainUpperCutExtendApp31 (J : ActualNativeCochainUpperCutCompare31 A B L)
    (f : Chain B U) (i : ℤ) : A.X i →ₗ[R] U.X i :=
  if h : L ≤ i then (f.app i).comp (J.move i h) else 0

theorem actualNativeCochainUpperCutExtendApp_read31 (J : ActualNativeCochainUpperCutCompare31 A B L)
    (f : Chain B U) (i : ℤ) (h : L ≤ i) (x : A.X i) :
    actualNativeCochainUpperCutExtendApp31 J f i x = f.app i (J.move i h x) := by
  simp only [actualNativeCochainUpperCutExtendApp31, dif_pos h, LinearMap.comp_apply]

def actualNativeCochainUpperCutExtend31 (J : ActualNativeCochainUpperCutCompare31 A B L)
    (f : Chain B U) (hU : ∀ (i : ℤ), i ≤ L → Subsingleton (U.X i)) :
    Chain A U where
  app := actualNativeCochainUpperCutExtendApp31 J f
  comm i x := by
    by_cases h : L ≤ i
    · rw [actualNativeCochainUpperCutExtendApp_read31 J f i h,
        actualNativeCochainUpperCutExtendApp_read31 J f (i+1) (by omega), f.comm, J.comm]
    · exact @Subsingleton.elim _ (hU (i+1) (by omega)) _ _

theorem actualNativeCochainUpperCutExtend_read31 (J : ActualNativeCochainUpperCutCompare31 A B L)
    (f : Chain B U) (hU : ∀ (i : ℤ), i ≤ L → Subsingleton (U.X i))
    (i : ℤ) (h : L ≤ i) (x : A.X i) :
    (actualNativeCochainUpperCutExtend31 J f hU).app i x = f.app i (J.move i h x) :=
  actualNativeCochainUpperCutExtendApp_read31 J f i h x

#print axioms actualNativeCochainUpperCutExtend31
#print axioms actualNativeCochainUpperCutExtend_read31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
