import HigherReconstruction.PeifferNodeCoord
import HigherReconstruction.PeifferPrimeCube

/-! # Extracting three tails from a formal series with vanishing box
No completion comparison or flatness is needed. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node
open PowerSeries PrimeGrowth
universe u

theorem lift_box {D : Type u} [CommRing D] (x : PowerSeries D) (n : ℕ) (a b : D)
    (h : ∀ i : ℕ, i<n → ∃ u v, coeff i x = a*u+b*v) :
    ∃ z s t, x = X^n*z + (C a*s+C b*t) := by
  have g (i : ℕ) : ∃ u v, i<n → coeff i x = a*u+b*v := by
    by_cases e : i<n
    · obtain ⟨u,v,hx⟩ := h i e
      exact ⟨u,v,fun _ => hx⟩
    · exact ⟨0,0,fun p => (e p).elim⟩
  choose s t ht using g
  have d : X^n ∣ x - (C a * mk s + C b * mk t) := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    rw [map_sub,map_add,coeff_C_mul,coeff_C_mul,coeff_mk,coeff_mk,ht i hi,sub_self]
  obtain ⟨z,hz⟩ := d
  exact ⟨z,mk s,mk t,sub_eq_iff_eq_add.mp hz⟩

variable {k : Type u} [Field k]
def rows (k : Type u) [Field k] (n : ℕ) : Triple k →ₗ[k] Cube k n :=
  LinearMap.pi fun i => LinearMap.pi fun j => LinearMap.pi fun l =>
    Cech.coord (l.val,i.val,j.val)

theorem tail_box (n : ℕ) (x : Triple k) (h : rows k n x = 0) :
    ∃ y z t, x = X^n*y + (C X^n*z+C (C X)^n*t) := by
  have g (i : ℕ) (hi : i<n) : ∃ u v, coeff i x = X^n*u+C X^n*v := by
    have p (j : ℕ) (hj : j<n) : ∃ w v, coeff j (coeff i x) = X^n*w+(0:O k)*v := by
      have d : X^n ∣ coeff j (coeff i x) := by
        apply X_pow_dvd_iff.mpr
        intro l hl
        exact congrFun (congrFun (congrFun h ⟨i,hi⟩) ⟨j,hj⟩) ⟨l,hl⟩
      obtain ⟨w,hw⟩ := d
      exact ⟨w,0,by rw [hw,zero_mul,add_zero]⟩
    obtain ⟨u,v,w,hz⟩ := lift_box (coeff i x) n (X^n) 0 p
    rw [map_pow,map_zero,zero_mul,add_zero] at hz
    exact ⟨u,v,hz⟩
  obtain ⟨y,z,t,e⟩ := lift_box x n (X^n) (C X^n) g
  rw [map_pow,map_pow] at e
  exact ⟨y,z,t,e⟩

#print axioms tail_box
end HigherReconstruction.ResidueDual.Node
