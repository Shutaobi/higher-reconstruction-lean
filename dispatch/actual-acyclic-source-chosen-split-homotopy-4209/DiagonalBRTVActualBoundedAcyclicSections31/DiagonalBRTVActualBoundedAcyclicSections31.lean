import HigherReconstruction.DiagonalBRTVActualBoundedAcyclicCyclesProjective31

/-! Actual chosen sections in the bounded acyclic projective complex;
the cycle retraction of every differential is precisely the differential. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open DiagonalEnriched (Acyclic)
universe u
variable {R : Type u} [CommRing R] (X : BoundedCoh R)
variable (h : Acyclic X.cochain) (hp : ∀ n, Module.Projective R (X.cochain.X n))

include h hp in
theorem boundedAcyclicSection_exists31 (n : ℤ) :
    ∃ s : boundedAcyclicCycles31 X (n+1) →ₗ[R] X.cochain.X n,
      (boundedAcyclicIntoCycles31 X n).comp s = LinearMap.id := by
  letI := boundedAcyclicCycles_projective31 X h hp (n+1)
  exact (boundedAcyclicIntoCycles31 X n).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (boundedAcyclicIntoCycles_surjective31 X h n))

def boundedAcyclicSection31 (n : ℤ) :
    boundedAcyclicCycles31 X (n+1) →ₗ[R] X.cochain.X n :=
  Classical.choose (boundedAcyclicSection_exists31 X h hp n)

theorem boundedAcyclicSection_right31 (n : ℤ) :
    (boundedAcyclicIntoCycles31 X n).comp (boundedAcyclicSection31 X h hp n) = LinearMap.id :=
  Classical.choose_spec (boundedAcyclicSection_exists31 X h hp n)

def boundedAcyclicRetract31 (n : ℤ) :
    X.cochain.X n →ₗ[R] boundedAcyclicCycles31 X n :=
  boundedAcyclicCycleRetract31 X n (boundedAcyclicSection31 X h hp n)
    (boundedAcyclicSection_right31 X h hp n)

theorem boundedAcyclicRetract_read31 (n : ℤ) (x : X.cochain.X n) :
    (boundedAcyclicRetract31 X h hp n x).val =
      x-boundedAcyclicSection31 X h hp n (boundedAcyclicIntoCycles31 X n x) := rfl

theorem boundedAcyclicRetract_onD31 (n : ℤ) (x : X.cochain.X n) :
    boundedAcyclicRetract31 X h hp (n+1) (X.cochain.d n x) = boundedAcyclicIntoCycles31 X n x :=
  LinearMap.congr_fun
    (boundedAcyclicCycleRetract_split31 X (n+1) (boundedAcyclicSection31 X h hp (n+1))
      (boundedAcyclicSection_right31 X h hp (n+1))) (boundedAcyclicIntoCycles31 X n x)

#print axioms boundedAcyclicSection_exists31
#print axioms boundedAcyclicSection_right31
#print axioms boundedAcyclicRetract_read31
#print axioms boundedAcyclicRetract_onD31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
