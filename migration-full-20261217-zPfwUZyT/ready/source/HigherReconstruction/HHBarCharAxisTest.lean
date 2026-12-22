import HigherReconstruction.HHBarCharStraighten

set_option linter.unusedSectionVars false

/-! Restriction to a single free coordinate: the coefficient test
only needs vanishing on the other coordinate generators. -/
noncomputable section
namespace HigherReconstruction.Characteristic.Flow
open MvPowerSeries FormalSeriesPartial FormalCoordinateErasure FormalShiftDerivatives

variable {k I : Type*} [Field k] [CharZero k] [DecidableEq I] (j : I)
local notation "dx" => coordDeriv (R:=k) j

variable {L : Type*} [CommRing L] {f : (MvPowerSeries I k)}

theorem derivative_zero (h : dx f = 0) : erase {j} f = f := by
  refine unique j (fun _ : Unit => erase {j} f) (fun _ => f) ?_ ?_ ()
  · intro u
    exact erase_twice _ _
  · intro m _ u
    rw [derivative_erase,h]

variable [Fintype I]

section Ring
variable {A : Type*} [CommRing A]
theorem erase_all (x : (MvPowerSeries I A)) : erase Finset.univ x = C (constantCoeff x) := by
  have e : mask (R:=A) (Finset.univ : Finset I) = 0 := by
    funext i
    simp [mask]
  rw [erase,e,rescale_zero_apply]

theorem test (g : (MvPowerSeries I A) →+* L) (T : Finset I) (h : ∀ i ∈ T, g (X i) = 0)
    (x : (MvPowerSeries I A)) : g x = g (erase T x) := by
  have le : coordinateIdeal (R:=A) T ≤ RingHom.ker g := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact h i hi
  have e := le (erase_difference_mem T x)
  rw [RingHom.mem_ker,map_sub,sub_eq_zero] at e
  exact e

theorem test_origin (g : (MvPowerSeries I A) →+* L) (h : ∀ i, g (X i) = 0)
    (x : (MvPowerSeries I A)) : g x = g (C (constantCoeff x)) := by
  rw [test g Finset.univ (fun i _ => h i) x,erase_all]

end Ring

theorem test_axis (g : (MvPowerSeries I k) →+* L) (h : ∀ i, i ≠ j → g (X i) = 0)
    (hx : dx f = 0) : g f = g (C (constantCoeff f)) := by
  have e := erase_insert (Finset.univ.erase j) j f
  rw [Finset.insert_erase (Finset.mem_univ j),derivative_zero j hx,erase_all] at e
  rw [test g (Finset.univ.erase j) (fun i hi => h i (Finset.mem_erase.mp hi).1) f,e]

#print axioms test_origin
#print axioms test_axis
end HigherReconstruction.Characteristic.Flow
