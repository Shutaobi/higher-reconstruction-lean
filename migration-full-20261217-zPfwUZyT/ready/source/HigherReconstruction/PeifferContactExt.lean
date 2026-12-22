import HigherReconstruction.HHBarCharHExtPolarFinite

/-! # Formal k-algebra homomorphisms are determined by the variables

A k-algebra map between formal local disks over a field is local:
subtract the constant coefficient of the image of a variable.
The proof of uniqueness is coefficientwise and makes no continuity
assumption on a supplied contact isomorphism. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar
open MvPowerSeries DiagonalMixed
universe u
variable {k I J : Type u} [Field k]
set_option maxHeartbeats 1200000

theorem constant_map (f : MvPowerSeries I k →ₐ[k] MvPowerSeries J k)
    (x : MvPowerSeries I k) : constantCoeff (f x) = constantCoeff x := by
  let b := constantCoeff (f x)
  by_contra e
  have z : IsUnit (x - C b) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff,map_sub,constantCoeff_C,isUnit_iff_ne_zero]
    exact sub_ne_zero.mpr (Ne.symm e)
  have w := (z.map f).map (constantCoeff (σ:=J) (R:=k))
  have cb : f (C b) = C b := f.commutes b
  rw [map_sub,cb,map_sub,constantCoeff_C,show constantCoeff (f x) = b from rfl,sub_self] at w
  exact not_isUnit_zero w

theorem disk_ext [Fintype I] (f g : MvPowerSeries I k →ₐ[k] MvPowerSeries J k)
    (h : ∀ i, f (X i) = g (X i)) : f = g := by
  classical
  have step (n : ℕ) : ∀ (x : MvPowerSeries I k) (p : J →₀ ℕ), p.degree < n →
      coeff p (f x - g x) = 0 := by
    induction n with
    | zero => intro x p hp; omega
    | succ n ih =>
      intro x p hp
      let b := constantCoeff x
      obtain ⟨v,hv⟩ := exists_splitting (x-C b) (by rw [map_sub,constantCoeff_C,sub_self])
      have s : f x - g x = ∑ i, f (X i) * (f (v i) - g (v i)) := by
        have e : f (C b) = C b := f.commutes b
        have w : g (C b) = C b := g.commutes b
        simp only [mul_sub,Finset.sum_sub_distrib]
        have t : (∑ i, f (X i) * g (v i)) = g (x-C b) := by
          rw [←hv,map_sum]
          exact Finset.sum_congr rfl (fun i _ => by rw [map_mul,h])
        have r : (∑ i, f (X i) * f (v i)) = f (x-C b) := by
          rw [←hv,map_sum]; simp only [map_mul]
        rw [t,r,map_sub,map_sub,e,w]
        abel
      rw [s,map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [coeff_mul]
      refine Finset.sum_eq_zero fun q hq => ?_
      by_cases d : q.1 = 0
      · rw [d,coeff_zero_eq_constantCoeff,constant_map,constantCoeff_X,zero_mul]
      have c : q.1.degree ≠ 0 := mt (Finsupp.degree_eq_zero_iff _).mp d
      have r : q.1.degree + q.2.degree = p.degree := by
        rw [←Finsupp.degree_add,Finset.mem_antidiagonal.mp hq]
      rw [ih (v i) q.2 (by omega),mul_zero]
  apply DFunLike.ext
  intro x
  apply sub_eq_zero.mp
  exact MvPowerSeries.ext fun p => by rw [step (p.degree+1) x p (by omega),map_zero]

#print axioms constant_map
#print axioms disk_ext
end HigherReconstruction.Characteristic.K.HExt.Polar

