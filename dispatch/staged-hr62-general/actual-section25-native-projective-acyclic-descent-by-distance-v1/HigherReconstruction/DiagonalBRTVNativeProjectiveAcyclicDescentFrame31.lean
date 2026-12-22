import HigherReconstruction.DiagonalBRTVBoundedCoh

/-! Adjacent homotopy coordinates on the literal bounded source. The
initial row and the zero padding use the given bounds of that source. -/

namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh.NativeProjectiveAcyclicDescent31

open DiagonalTower (Chain Cochain)

universe u

structure Cell31 {R : Type u} [CommRing R] {P : BoundedCoh R}
    {C : Cochain.{u, u} R} (f : Chain P.cochain C) (n : ℤ) where
  current : P.cochain.X (n + 1) →ₗ[R] C.X n
  successor : P.cochain.X (n + 1 + 1) →ₗ[R] C.X (n + 1)
  row : ∀ x : P.cochain.X (n + 1),
    f.app (n + 1) x = C.d n (current x) + successor (P.cochain.d (n + 1) x)

def rowIndex31 (U : ℤ) (m : ℕ) : ℤ := U - (m : ℤ)

theorem rowIndex_zero31 (U : ℤ) : rowIndex31 U 0 = U := by
  simp [rowIndex31]

theorem rowIndex_succ31 (U : ℤ) (m : ℕ) :
    rowIndex31 U (m + 1) + 1 = rowIndex31 U m := by
  unfold rowIndex31
  omega

theorem rowIndex_atDistance31 {U n : ℤ} (hn : n ≤ U) :
    rowIndex31 U (U - n).toNat = n := by
  unfold rowIndex31
  rw [Int.toNat_of_nonneg (sub_nonneg.mpr hn)]
  omega

variable {R : Type u} [CommRing R] {P : BoundedCoh R} {C : Cochain.{u, u} R}
variable (f : Chain P.cochain C)

def reindexCell31 {a b : ℤ} (e : a = b) (cell : Cell31 f a) : Cell31 f b := by
  cases e
  exact cell

def topCell31 : Cell31 f P.upper where
  current := 0
  successor := 0
  row := by
    intro x
    letI : Subsingleton (P.cochain.X (P.upper + 1)) :=
      P.outside (P.upper + 1) (Or.inr (by omega))
    have hx : x = 0 := Subsingleton.elim _ _
    simp [hx]

theorem offSourceHom_zero31 (n : ℤ) (hn : n + 1 < P.lower ∨ P.upper < n + 1)
    (h : P.cochain.X (n + 1) →ₗ[R] C.X n) : h = 0 := by
  letI : Subsingleton (P.cochain.X (n + 1)) := P.outside (n + 1) hn
  apply LinearMap.ext
  intro x
  have hx : x = 0 := Subsingleton.elim _ _
  simp [hx]

#print axioms rowIndex_succ31
#print axioms rowIndex_atDistance31
#print axioms topCell31
#print axioms offSourceHom_zero31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh.NativeProjectiveAcyclicDescent31
