import HigherReconstruction.DiagonalEnrichedExternal
import HigherReconstruction.DiagonalEnrichedLeibniz

/-! # The enriched action of every homogeneous probe morphism on Φ -/
namespace HigherReconstruction.DiagonalEnriched
noncomputable section
open DiagonalRight DiagonalTower DiagonalWeights DiagonalTriangle
open DiagonalCurved FormalDiagonalHessian
universe u
variable {A : Type u} [CommRing A] {p : Periodic A} {n q t : ℤ}
variable (Y : Probe A p)

variable (X Z T : Probe A p)

def pushProbe : Chain ((source A p).arrows X Z) (maps (phi Y X) (phi Y Z)) :=
  yoneda Y X (rep Z.obj) (Natural.id (phi Y Z))

theorem push_one :
    (pushProbe Y X X).app 0 ((source A p).unit X) = one (phi Y X) := by
  apply graded_ext
  intro W q t e x
  obtain rfl : q=t := by omega
  rfl

theorem push_mul (f : ((source A p).arrows X Z).X q) (g : ((source A p).arrows Z T).X n) :
    (pushProbe Y X T).app (n+q) ((source A p).mul n q g f) =
      times rfl ((pushProbe Y Z T).app n g) ((pushProbe Y X Z).app q f) := by
  apply graded_ext
  intro W r t e x
  rfl

variable (J : ModuleR (alg Y))

def probeAction (n q t : ℤ) (e : n+q=t) :
    ((source A p).arrows X Z).X q →ₗ[A]
      (maps (phi Y Z) J).X n →ₗ[A] (maps (phi Y X) J).X t where
  toFun g := {
    toFun z := times e z ((pushProbe Y X Z).app q g)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  map_add' g f := by
    apply LinearMap.ext
    intro z
    change times e z ((pushProbe Y X Z).app q (g+f)) = _
    rw [map_add,times_add]
    rfl
  map_smul' a g := by
    apply LinearMap.ext
    intro z
    change times e z ((pushProbe Y X Z).app q (a • g)) = _
    rw [map_smul]
    apply graded_ext
    intro W r s h x
    exact map_smul (z.val W (q+r) s ⟨by omega⟩) a _

#print axioms push_mul
#print axioms probeAction
end
end HigherReconstruction.DiagonalEnriched
