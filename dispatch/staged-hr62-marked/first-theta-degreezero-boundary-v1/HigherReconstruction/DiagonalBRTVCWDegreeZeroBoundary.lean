import HigherReconstruction.DiagonalEnrichedBoundaries

/-! The native boundary criterion with an explicit index alignment.
Use HEq to type the witness before identifying the successor index;
this avoids elaborating an integer arithmetic cast through a large
dependent carrier. The equality witness is unchanged after alignment. -/

namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.CWDegreeZeroBoundary
open DiagonalTower (Cochain)
open DiagonalEnriched (boundaries boundary_at)
universe u v
variable {k : Type u} [CommRing k]

theorem boundary_at_index (D : Cochain.{u,v} k) {i j : ℤ} (h : i+1 = j) (x : D.X j) :
    x ∈ boundaries D j ↔ ∃ z : D.X i, HEq (D.d i z) x := by
  subst j
  constructor
  · intro hx
    obtain ⟨z,hz⟩ := (boundary_at (D:=D) (n:=i) x).1 hx
    exact ⟨z, heq_of_eq hz⟩
  · rintro ⟨z,hz⟩
    exact (boundary_at (D:=D) (n:=i) x).2 ⟨z, eq_of_heq hz⟩

theorem boundary_at_zero (D : Cochain.{u,v} k) (x : D.X 0) :
    x ∈ boundaries D 0 ↔ ∃ z : D.X (-1), HEq (D.d (-1) z) x :=
  boundary_at_index D (i:=(-1)) (j:=0) (by omega) x

#print axioms boundary_at_zero
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.CWDegreeZeroBoundary
