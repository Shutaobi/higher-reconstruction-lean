import HigherReconstruction.D5GeoSqrt
import HigherReconstruction.D5GeoFoldCentre
import Mathlib.RingTheory.MvPowerSeries.Substitution

/-! # Square roots of multivariate units for the odd-axis extension

The square root is a coordinate substitution into the one-variable
coefficient recursion, using only a root of the constant coefficient. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar
open D5Contact.Formal.Geometry MvPowerSeries
universe u v
variable {k : Type u} [Field k] [CharZero k] {I : Type v}

private theorem translate (b : k) (hb : b ≠ 0) (z : MvPowerSeries I k)
    (hz : constantCoeff z = 0) : ∃ x, x^2 = C (b^2) + z := by
  have h : HasSubst (fun _ : Unit => z) := hasSubst_of_constantCoeff_zero (fun _ => hz)
  let e : PowerSeries k →ₐ[k] MvPowerSeries I k := substAlgHom h
  have c : e (PowerSeries.C (b^2)) = C (b^2) := e.commutes (b^2)
  have x : e PowerSeries.X = z := substAlgHom_X h ()
  have a := Lift.root_square b (mul_ne_zero (by norm_num) hb)
  refine ⟨e (Lift.root b),?_⟩
  rw [←map_pow e,a,map_add,c,x]

omit [CharZero k] in
private theorem root_unit (u x : MvPowerSeries I k) (hu : IsUnit u) (h : x^2 = u) :
    ∃ r : (MvPowerSeries I k)ˣ, (r : MvPowerSeries I k)^2 = u := by
  have eq : IsUnit (x*x) := by rw [←pow_two,h]; exact hu
  obtain ⟨r,hr⟩ := isUnit_mul_self_iff.mp eq
  exact ⟨r,by rw [hr,h]⟩

theorem sqrt_unit (roots : HHPrimitive.Block.RootCondition k)
    (u : MvPowerSeries I k) (hu : IsUnit u) :
    ∃ r : (MvPowerSeries I k)ˣ, (r : MvPowerSeries I k) ^ 2 = u := by
  obtain ⟨b,hb⟩ := Odd.squares roots (constantCoeff u)
  have nz : b ≠ 0 := by
    intro e
    apply (hu.map (constantCoeff (σ:=I) (R:=k))).ne_zero
    rw [← hb,e,zero_pow (by decide : 2 ≠ 0)]
  have h : constantCoeff (u-C (b^2)) = 0 := by
    rw [map_sub,constantCoeff_C,hb,sub_self]
  obtain ⟨x,hx⟩ := translate b nz _ h
  exact root_unit u x hu (hx.trans (by abel))

#print axioms sqrt_unit
end HigherReconstruction.Characteristic.K.HExt.Polar

