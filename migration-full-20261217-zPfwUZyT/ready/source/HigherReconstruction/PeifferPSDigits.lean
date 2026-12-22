import HigherReconstruction.PeifferLocalSeries

/-! # Division with a fixed finite set of leading coefficients
The coefficient ring is arbitrary commutative. A compatible recursive
decomposition is enough since each coefficient sees only a finite prefix.
-/
noncomputable section
namespace HigherReconstruction.SeriesRing
open PowerSeries
universe u v w
variable {A : Type u} [CommRing A]

section
variable {V : Type v} {ι : Type w} [Fintype ι]
  (g : V → PowerSeries A) (F : ι → PowerSeries A)
  (digit : V → ι → A) (step : V → V)

def expandDigits (x : V) (i : ι) : PowerSeries A :=
  mk fun n => digit (step^[n] x) i

omit [Fintype ι] in
theorem shift (x : V) (i : ι) : expandDigits digit step x i =
    C (digit x i)+X*expandDigits digit step (step x) i := by
  ext n
  cases n with
  | zero => simp only [expandDigits,coeff_mk,map_add,coeff_zero_X_mul,add_zero,coeff_C,
      if_true,Function.iterate_zero_apply]
  | succ n => simp only [expandDigits,coeff_mk,map_add,coeff_succ_X_mul,coeff_C,
      if_neg (Nat.succ_ne_zero _),zero_add,Function.iterate_succ_apply]

def remd (x : V) : PowerSeries A := g x - ∑ i, expandDigits digit step x i * F i
variable (split : ∀ x, g x = (∑ i, C (digit x i) * F i) + X * g (step x))
include split

theorem remd_step (x : V) : remd g F digit step x = X * remd g F digit step (step x) := by
  rw [remd,remd,mul_sub,Finset.mul_sum]
  conv_lhs => lhs; rw [split x]
  simp_rw [shift digit step x,add_mul,mul_assoc]
  rw [Finset.sum_add_distrib,add_sub_add_left_eq_sub]

theorem expansion (x : V) : g x = ∑ i, expandDigits digit step x i * F i := by
  apply sub_eq_zero.mp
  change remd g F digit step x = 0
  have h (n : ℕ) (y : V) : X^n ∣ remd g F digit step y := by
    induction n generalizing y with
    | zero => rw [pow_zero];exact one_dvd _
    | succ n ih =>
      obtain ⟨z,hz⟩ := ih (step y)
      exact ⟨z,by rw [remd_step g F digit step split y,hz,pow_succ',mul_assoc]⟩
  ext n
  exact (X_pow_dvd_iff.mp (h (n+1) x) n (Nat.lt_succ_self n)).trans (map_zero _).symm
end

theorem unit_of_head (x : PowerSeries A) (h : IsUnit (constantCoeff x)) : IsUnit x := by
  obtain ⟨b,hb⟩ := h.exists_right_inv
  let c (y : PowerSeries A) := constantCoeff y * b
  have div (y : PowerSeries A) : X ∣ y - C (c y)*x := by
    apply X_dvd_iff.mpr
    rw [map_sub,map_mul,constantCoeff_C]
    dsimp only [c]
    rw [mul_assoc,mul_comm b,hb,mul_one,sub_self]
  choose step hstep using div
  have sp (y : PowerSeries A) : y =
      (∑ _i : Unit, C (c y)*x) + X*step y := by
    rw [←hstep]
    simp
  have e := expansion id (fun _ : Unit => x) (fun y _ => c y) step sp 1
  let z := expandDigits (fun y (_ : Unit) => c y) step 1 ()
  have f : z*x=1 := by simpa only [id_eq,Fintype.sum_unique] using e.symm
  exact ⟨⟨x,z,(mul_comm x z).trans f,f⟩,rfl⟩

#print axioms expansion
#print axioms unit_of_head
end HigherReconstruction.SeriesRing

