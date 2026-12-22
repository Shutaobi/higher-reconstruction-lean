import HigherReconstruction.DiagonalBRTVNativeProjectiveAcyclicDescentCoherence31

/-! A single degreewise homotopy family on the unchanged native source
and target. This leaves localization and the cone-to-lift read separate. -/

noncomputable section

namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh.NativeProjectiveAcyclicDescent31

open DiagonalTower (Chain Cochain)
open DiagonalEnriched (Acyclic)

universe u

variable {R : Type u} [CommRing R] {P : BoundedCoh R} {C : Cochain.{u, u} R}
variable (f : Chain P.cochain C) (hC : Acyclic C)
  (hp : ∀ i, Module.Projective R (P.cochain.X i))

def globalHomRow31 (n : ℤ) : P.cochain.X (n + 1) →ₗ[R] C.X n :=
  if hn : n ≤ P.upper then (descendingCellAt31 f hC hp hn).current else 0

theorem globalHomRow_current_read31 (n : ℤ) (hn : n ≤ P.upper) :
    globalHomRow31 f hC hp n = (descendingCellAt31 f hC hp hn).current :=
  dif_pos hn

theorem globalHomRow_above31 (n : ℤ) (hn : ¬ n ≤ P.upper) :
    globalHomRow31 f hC hp n = 0 :=
  dif_neg hn

theorem globalHomRow_successor_read31 (n : ℤ) (hn : n ≤ P.upper) :
    globalHomRow31 f hC hp (n + 1) = (descendingCellAt31 f hC hp hn).successor := by
  by_cases hNext : n + 1 ≤ P.upper
  · exact (globalHomRow_current_read31 f hC hp (n + 1) hNext).trans
      (descendingCellAt_successor_below31 f hC hp hNext).symm
  · have hPad : (descendingCellAt31 f hC hp hn).successor = 0 :=
      offSourceHom_zero31 (P := P) (C := C) (n + 1) (Or.inr (by omega)) _
    exact (globalHomRow_above31 f hC hp (n + 1) hNext).trans hPad.symm

theorem globalHomRow_identity31 (n : ℤ) (x : P.cochain.X (n + 1)) :
    f.app (n + 1) x =
      C.d n (globalHomRow31 f hC hp n x) +
        globalHomRow31 f hC hp (n + 1) (P.cochain.d (n + 1) x) := by
  by_cases hn : n ≤ P.upper
  · rw [globalHomRow_current_read31 f hC hp n hn,
      globalHomRow_successor_read31 f hC hp n hn]
    exact (descendingCellAt31 f hC hp hn).row x
  · letI : Subsingleton (P.cochain.X (n + 1)) :=
      P.outside (n + 1) (Or.inr (by omega))
    have hx : x = 0 := Subsingleton.elim _ _
    simp [hx]

theorem globalHomRow_zeroOfOutside31 (n : ℤ)
    (hn : n + 1 < P.lower ∨ P.upper < n + 1) :
    globalHomRow31 f hC hp n = 0 :=
  offSourceHom_zero31 (P := P) (C := C) n hn _

#print axioms globalHomRow_successor_read31
#print axioms globalHomRow_identity31
#print axioms globalHomRow_zeroOfOutside31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh.NativeProjectiveAcyclicDescent31
end
