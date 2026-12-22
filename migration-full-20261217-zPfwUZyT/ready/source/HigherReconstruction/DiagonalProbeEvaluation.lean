import HigherReconstruction.DiagonalProbeArrows

/-! # The mapping module and the natural transformation represented by evaluation -/
namespace HigherReconstruction.DiagonalEnriched
noncomputable section
open DiagonalRight DiagonalTower DiagonalWeights DiagonalTriangle
open DiagonalCurved FormalDiagonalHessian
universe u
variable {A : Type u} [CommRing A] {p : Periodic A} {n q t : ℤ}
variable (Y : Probe A p)

def fromPoint (J : ModuleR (alg Y)) : ModuleR (source A p) where
  c X := maps (phi Y X) J
  act {X Z} := probeAction Y X Z J
  unital X n z := by
    change times (add_zero n) z ((pushProbe Y X X).app 0 ((source A p).unit X)) = z
    rw [push_one,times_one]
  assoc {X Z T} n q r z g f := by
    change times rfl (times rfl z ((pushProbe Y Z T).app q g)) ((pushProbe Y X Z).app r f) =
      times (add_assoc n q r).symm z ((pushProbe Y X T).app (q+r) ((source A p).mul q r g f))
    rw [push_mul,times_assoc _ _ rfl (add_assoc n q r).symm]
  leibniz {X Z} n q z g := by
    have h := times_d rfl z ((pushProbe Y X Z).app q g)
    rw [(pushProbe Y X Z).comm] at h
    exact h

variable (M : ModuleR (source A p)) {J : ModuleR (alg Y)}
    (η : Natural (restrict Y M) J)

def comparison : Natural M (fromPoint Y J) where
  atObj X := yoneda Y X M η
  natural {X Z} n q t e g x := by
    apply graded_ext
    intro W r s h f
    change (η.atObj W).app s (M.act t r s h f (M.act n q t e g x)) =
      (η.atObj W).app s (M.act n (q+r) s (by omega) ((source A p).mul q r g f) x)
    rw [act_assoc M e h (show n+(q+r)=s by omega)]

#print axioms fromPoint
#print axioms comparison
end
end HigherReconstruction.DiagonalEnriched
