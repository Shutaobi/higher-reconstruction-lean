import HigherReconstruction.DiagonalBRTVNativePerfectPullback31

/-! Actual cohomological shift by one on finite bounded coherent complexes.
Its differential is minus the old differential. The native elementwise
quasi-isomorphism conditions are transported without adding a cone axiom. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open DiagonalTower (Chain Quasi)
universe u
variable {R : Type u} [CommRing R]

def shiftOne31 (X : BoundedCoh R) : BoundedCoh R where
  cochain := {
    X := fun i => X.cochain.X (i+1)
    d := fun i => -X.cochain.d (i+1)
    dd := by
      intro i a
      change -X.cochain.d (i+1+1) (-X.cochain.d (i+1) a) = 0
      rw [map_neg, X.cochain.dd, neg_zero, neg_zero] }
  finiteTerm i := X.finiteTerm (i+1)
  lower := X.lower - 1
  upper := X.upper - 1
  outside := by
    intro i h
    change i < X.lower-1 ∨ X.upper-1 < i at h
    exact X.outside (i+1) (by omega)

variable {X Y : BoundedCoh R}

def shiftOneMap31 (g : Chain X.cochain Y.cochain) :
    Chain (shiftOne31 X).cochain (shiftOne31 Y).cochain where
  app i := g.app (i+1)
  comm i x := by
    change -Y.cochain.d (i+1) (g.app (i+1) x) =
      g.app (i+1+1) (-X.cochain.d (i+1) x)
    rw [map_neg, g.comm]

theorem shiftOneMap31_quasi (g : Chain X.cochain Y.cochain) (hg : Quasi g) :
    Quasi (shiftOneMap31 g) := by
  constructor
  · intro n y hy
    change -Y.cochain.d (n+1+1) y = 0 at hy
    obtain ⟨x,hx,w,hw⟩ := hg.lift (n+1) y (neg_eq_zero.mp hy)
    refine ⟨x, ?_, -w, ?_⟩
    · change -X.cochain.d (n+1+1) x = 0
      rw [hx, neg_zero]
    · change g.app (n+1+1) x + (-Y.cochain.d (n+1) (-w)) = y
      rw [map_neg, neg_neg, hw]
  · rintro n x hx ⟨w,hw⟩
    change -X.cochain.d (n+1+1) x = 0 at hx
    change -Y.cochain.d (n+1) w = g.app (n+1+1) x at hw
    have h : Y.cochain.d (n+1) (-w) = g.app (n+1+1) x :=
      (map_neg (Y.cochain.d (n+1)) w).trans hw
    obtain ⟨a,ha⟩ := hg.detect (n+1) x (neg_eq_zero.mp hx) ⟨-w,h⟩
    refine ⟨-a, ?_⟩
    change -X.cochain.d (n+1) (-a) = x
    rw [map_neg, neg_neg, ha]

theorem shiftOne31_projective {P : BoundedCoh R} (hP : NativeBoundedProjective31 P) :
    NativeBoundedProjective31 (shiftOne31 P) :=
  fun i => hP (i+1)

#print axioms shiftOne31
#print axioms shiftOneMap31
#print axioms shiftOneMap31_quasi
#print axioms shiftOne31_projective
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
