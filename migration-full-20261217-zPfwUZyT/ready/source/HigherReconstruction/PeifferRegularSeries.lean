import HigherReconstruction.PeifferRegularBound
import HigherReconstruction.PeifferPSNoetherian

/-! # Adjoining a formal power series variable and the third-syzygy bound -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient
open PowerSeries ExtTest
universe u

def variableX (R : Type u) [CommRing R] : Variable R (PowerSeries R) where
  x := X
  rho := {
    toRingHom := constantCoeff
    commutes' c := constantCoeff_C c }
  regular := by
    intro a b e
    ext n
    have t := congrArg (coeff (n+1)) e
    rwa [coeff_succ_X_mul,coeff_succ_X_mul] at t
  jac := by
    apply Ideal.mem_jacobson_iff.mpr
    intro y
    obtain ⟨z,e⟩ := (SeriesRing.unit_of_head (y*X+1)
      (by rw [map_add,map_mul,constantCoeff_X,mul_zero,zero_add,map_one]
          exact isUnit_one)).exists_left_inv
    refine ⟨z,?_⟩
    rw [Ideal.mem_bot,sub_eq_zero]
    simpa only [mul_add,mul_one,mul_assoc] using e
  ker _ := X_dvd_iff.symm

variable (k : Type u) [Field k]

theorem field_test (V : Type u) [AddCommGroup V] [Module k V] : Test k k 0 V :=
  fun _ => Embedding.projective_lifts _

/-- Keep R abstract at the point of application: the scalar inclusion
is R → R[[X]] by constants, not the distinct functorial map on series. -/
theorem series_step (R : Type u) [CommRing R] [Algebra k R] [IsNoetherianRing R]
    (n : ℕ) (h : ∀ (V : Type u) [AddCommGroup V] [Module R V], Test k R n V)
    (V : Type u) [AddCommGroup V] [Module (PowerSeries R) V] :
    Test k (PowerSeries R) (n+1) V := by
  haveI := SeriesRing.power_noetherian R
  exact (variableX R).all_step k n h V

theorem third_series :
    ThirdProjective (PowerSeries (PowerSeries (PowerSeries k))) := by
  haveI : IsNoetherianRing (PowerSeries k) := SeriesRing.power_noetherian k
  haveI : IsNoetherianRing (PowerSeries (PowerSeries k)) :=
    SeriesRing.power_noetherian (PowerSeries k)
  have h := series_step k k 0 (field_test k)
  have h' := series_step k (PowerSeries k) 1 h
  have h'' := series_step k (PowerSeries (PowerSeries k)) 2 h'
  intro V _ _
  exact syzygy k 3 (h'' V)

#print axioms variableX
#print axioms third_series
end HigherReconstruction.FiniteQuotient

