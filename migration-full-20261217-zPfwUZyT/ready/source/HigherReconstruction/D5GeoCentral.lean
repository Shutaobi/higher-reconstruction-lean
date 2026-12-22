import HigherReconstruction.D5GeoDetour
import HigherReconstruction.D5GeoEndCorner
import Mathlib.RingTheory.MvPowerSeries.Inverse

/-!
# The central square-zero cycle in A_x over K[[t]]

The formula in fact works in every member of this family. The
coefficient is annihilated by t², not just by an unspecified series of
positive order. All module actions are those of the actual quotient.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

namespace Moment
open CompletedQuotient
open CompletedGinzburg (finish finish_append composable_append)
open CompletedPathProduct (coeffs sumCuts sumCuts_only_first sumCuts_only_last)

namespace Disk
open GenericDoubleRoot Singular
variable {K : Type*} [Field K]

def t : Base K := PowerSeries.X
def ideal (K : Type*) [Field K] : Ideal (Base K) := Ideal.span {t}

abbrev Quot (c : K) := A (ideal K) (Weyl.diskArc c)

def half : Base K := PowerSeries.C (1/2 : K)
def cycle (c : K) : Quot c := (diagram (ideal K) (Weyl.diskArc c)).z half

theorem divides (c : K) (i : V) : (t : Base K)^2 ∣ Weyl.diskArc c i := by
  fin_cases i <;> exact dvd_mul_right _ _

theorem first_dvd (c : K) : Weyl.diskArc c 0 ∣ (t : Base K)^2 := by
  let g := arcCore PowerSeries.C (t : Base K) 1 + PowerSeries.C c * t^5 *
    ((arcCore PowerSeries.C t (-1) * arcCore PowerSeries.C t 2) *
      (arcCore PowerSeries.C t 3 * arcCore PowerSeries.C t 4))
  have hg : IsUnit g := by
    apply MvPowerSeries.isUnit_iff_constantCoeff.mpr
    change IsUnit (PowerSeries.constantCoeff g)
    simp [g,t,arcCore]
  change (t : Base K)^2 * g ∣ t^2
  obtain ⟨y,hy⟩ := hg.exists_right_inv
  exact ⟨y,by rw [mul_assoc,hy,mul_one]⟩

theorem first_gamma (c : K) : Weyl.diskArc c 0 ∣ Diagram.γ (Weyl.diskArc c) := by
  apply dvd_mul_of_dvd_right
  exact dvd_sub (dvd_refl _) ((first_dvd c).trans (divides c 2))

variable [CharZero K]

theorem halves : (half : Base K)+half=1 := by
  rw [half,← map_add,add_halves,map_one]

theorem sign (c : K) : Weyl.diskArc c 1 = -Weyl.diskArc c 0 :=
  b2_neg _ _ _

theorem central (c : K) : ∀ y : Quot c, cycle c*y=y*cycle c := by
  let D := diagram (ideal K) (Weyl.diskArc c)
  exact (central_iff (cycle c) (D.left_z half) (D.right_z half)).mpr
    ⟨D.zu half halves (sign c),D.vz half halves (sign c)⟩

theorem square (c : K) : cycle c ^ 2 = 0 :=
  (diagram (ideal K) (Weyl.diskArc c)).square half halves (sign c) (first_gamma c)

theorem killed (c : K) : (t : Base K)^2 • cycle c = 0 := by
  obtain ⟨x,hx⟩ := first_dvd c
  have hm : Weyl.diskArc c 0 • cycle c = 0 :=
    (diagram (ideal K) (Weyl.diskArc c)).αz half halves (sign c)
  rw [hx,mul_comm,mul_smul,hm,smul_zero]

theorem at_zero :
    (∀ y : Quot (0 : K), cycle 0*y=y*cycle 0) ∧
    (t : Base K)^2 • cycle (0 : K) = 0 ∧ cycle (0 : K) ^ 2 = 0 :=
  ⟨central _,killed _,square _⟩

end Disk

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
