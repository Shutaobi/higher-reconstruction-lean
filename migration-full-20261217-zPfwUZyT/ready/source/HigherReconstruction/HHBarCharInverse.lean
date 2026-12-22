import HigherReconstruction.HHBarCharFlow

/-! A section-preserving endomorphism fixing the normal parameter is invertible.
No topological inverse theorem or continuity of the endomorphism is needed. -/
noncomputable section
namespace HigherReconstruction.Characteristic.Flow
open MvPowerSeries FormalSeriesPartial FormalCoordinateErasure FormalShiftDerivatives

variable {k I : Type*} [Field k] [DecidableEq I] (j : I)
local notation "dx" => coordDeriv (R:=k) j

omit [DecidableEq I] in
theorem coeff_X_succ (m : Index I) (f : (MvPowerSeries I k)) :
    coeff (m + bump j) (X j * f) = coeff m f := by
  rw [add_comm, bump, MvPowerSeries.X, coeff_add_monomial_mul, one_mul]

variable (e : (MvPowerSeries I k) →ₐ[k] (MvPowerSeries I k))
    (he : ∀ f, erase {j} (e f) = erase {j} f)
    (hx : e (X j) = X j)

def tail (f : (MvPowerSeries I k)) := divideX j (f - e (erase {j} f))
def back (f : (MvPowerSeries I k)) : (MvPowerSeries I k) :=
  fun m => coeff (m.erase j) ((tail j e)^[m j] f)

include he in
theorem peel (f : (MvPowerSeries I k)) : f = e (erase {j} f) + X j * tail j e f := by
  rw [tail,← erase_single_difference,map_sub,he,erase_twice]
  rw [sub_self,sub_zero]; ring

theorem back_step (f : (MvPowerSeries I k)) : back j e f = erase {j} f + X j * back j e (tail j e f) := by
  apply MvPowerSeries.ext
  apply all_coeff j
  · intro m h
    have hn : ¬ bump j ≤ m := fun t => by
      have u := t j
      rw [bump_here,h] at u
      omega
    unfold bump at hn
    rw [map_add,coeff_erase_single, if_pos h, MvPowerSeries.X,coeff_monomial_mul, if_neg hn,
        add_zero]
    change coeff (m.erase j) ((tail j e)^[m j] f) = coeff m f
    rw [Finsupp.erase_of_notMem_support (by simpa using h), h, Function.iterate_zero_apply]
  · intro m _
    rw [map_add,coeff_erase_single,Finsupp.add_apply,bump_here,if_neg (Nat.succ_ne_zero _),
        zero_add,coeff_X_succ]
    change coeff ((m + bump j).erase j) ((tail j e)^[(m + bump j) j] f) =
      coeff (m.erase j) ((tail j e)^[m j] (tail j e f))
    rw [Finsupp.erase_add, Finsupp.add_apply,bump_here, bump, Finsupp.erase_single,add_zero,
        Function.iterate_succ_apply]

include he hx in
theorem right (f : (MvPowerSeries I k)) : e (back j e f) = f := by
  suffices H : ∀ m : Index I, ∀ y : (MvPowerSeries I k), coeff m (e (back j e y)) = coeff m y from
    MvPowerSeries.ext fun m => H m f
  apply all_coeff j
  · intro m h y
    have c := congrArg (coeff m) (he (back j e y))
    rw [coeff_erase_single,coeff_erase_single,if_pos h,if_pos h] at c
    rw [c]
    change coeff (m.erase j) ((tail j e)^[m j] y) = coeff m y
    rw [Finsupp.erase_of_notMem_support (by simpa using h), h, Function.iterate_zero_apply]
  · intro m h y
    rw [back_step, map_add,map_mul,hx,map_add,coeff_X_succ,h]
    have c := congrArg (coeff (m+bump j)) (peel j e he y)
    rw [map_add,coeff_X_succ] at c
    exact c.symm

include he hx in
theorem kernel (f : (MvPowerSeries I k)) (hf : e f = 0) : f = 0 := by
  suffices H : ∀ m : Index I, ∀ y : (MvPowerSeries I k), e y = 0 → coeff m y = 0 from
    MvPowerSeries.ext fun m => (H m f hf).trans (map_zero _).symm
  have er : ∀ y, e y = 0 → erase {j} y = 0 := by
    intro y h
    rw [← he,h,map_zero]
  apply all_coeff j
  · intro m h y u
    have c := congrArg (coeff m) (er y u)
    rwa [coeff_erase_single,if_pos h,map_zero] at c
  · intro m h y u
    have eq := erase_single_difference j y
    rw [er y u,sub_zero] at eq
    have c := congrArg e eq
    rw [u,map_mul,hx] at c
    exact (congrArg (coeff (m + bump j)) eq).trans
      ((coeff_X_succ j m _).trans (h _ (coordinate_regular j _ c.symm)))

include he hx in
theorem bijective : Function.Bijective e := by
  refine ⟨?_,fun f => ⟨_,right j e he hx f⟩⟩
  intro a b h
  exact sub_eq_zero.mp (kernel j e he hx (a-b) (by rw [map_sub,h,sub_self]))

variable [CharZero k] (V : Derivation k (MvPowerSeries I k) (MvPowerSeries I k))
def coordinateChange (hj : V (X j) = 1) : (MvPowerSeries I k) ≃ₐ[k] (MvPowerSeries I k) :=
  AlgEquiv.ofBijective (hom j V)
    (bijective j (hom j V) (hom_erase j V) (hom_X j V hj))

#print axioms bijective
#print axioms coordinateChange
end HigherReconstruction.Characteristic.Flow
