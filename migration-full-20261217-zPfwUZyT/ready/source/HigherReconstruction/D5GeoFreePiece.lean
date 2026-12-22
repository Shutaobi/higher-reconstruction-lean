import HigherReconstruction.GHNonfree
import HigherReconstruction.PeifferStableMap
/-! Primitive images: one unit matrix coefficient of a projector
forces its summand to be a free line. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Moment
namespace Transfer
namespace Restriction
open Summands FiniteQuotient
universe u
variable {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
set_option maxHeartbeats 850000

theorem unit_coefficient {e : Module.End R M} (he : Primitive e)
    (z : M) (p : M →ₗ[R] R) (h : IsUnit (p (e z))) [Nontrivial R] :
    ∃ (i : R →ₗ[R] M) (j : M →ₗ[R] R), i.comp j = e ∧ j.comp i = LinearMap.id := by
  let i := LinearMap.toSpanSingleton R M (e z)
  let j := (↑h.unit⁻¹ : R) • (p.comp e)
  have ee (x : M) : e (e x) = e x := LinearMap.congr_fun he.1 x
  have hi : e.comp i = i := by
    apply LinearMap.ext
    intro a
    change e (a • e z) = a • e z
    rw [map_smul,ee]
  have hj : j.comp e = j := by
    apply LinearMap.ext
    intro x
    change (↑h.unit⁻¹ : R) * p (e (e x)) = (↑h.unit⁻¹ : R) * p (e x)
    rw [ee]
  have hji : j.comp i = LinearMap.id := by
    apply LinearMap.ext
    intro a
    change (↑h.unit⁻¹ : R) * p (e (a • e z)) = a
    rw [map_smul,ee,map_smul,smul_eq_mul,mul_left_comm]
    change a * ((↑h.unit⁻¹ : R) * ↑h.unit) = _
    rw [Units.inv_mul,mul_one]
  exact ⟨i,j,recognize e he i j hji hi hj,hji⟩

/-- The extending vertex and no other primitive vertex can represent
the free summand in a basic frame on R ⊕ M. -/
theorem coefficient_nonunit [Nontrivial R] {Γ : Type u} [Ring Γ]
    {e : Option V → Γ} (frame : Basic e)
    (φ : Γ ≃+* Module.End R (R × M))
    (mark : φ (e none) = (Standard.C R M).e)
    (v : V) (p : (R × M) →ₗ[R] R) (z : R × M) :
    ¬ IsUnit (p (φ (e (some v)) z)) := by
  intro hu
  obtain ⟨i,j,ij,ji⟩ := unit_coefficient (primitive_image φ (frame.1 (some v))) z p hu
  let a := Standard.C R M
  have sp : a.p.comp a.j = LinearMap.id := LinearMap.ext a.split
  have ij' : (i.comp a.p) * (a.j.comp j) = φ (e (some v)) := by
    change i.comp ((a.p.comp a.j).comp j) = _
    rw [sp,LinearMap.id_comp,ij]
  have ji' : (a.j.comp j) * (i.comp a.p) = φ (e none) := by
    change a.j.comp ((j.comp i).comp a.p) = _
    rw [ji,LinearMap.id_comp,mark]
    rfl
  have bad := frame.2 (some v) none ⟨φ.symm (i.comp a.p),φ.symm (a.j.comp j),
    by rw [←map_mul,ij',φ.symm_apply_apply],by rw [←map_mul,ji',φ.symm_apply_apply]⟩
  cases bad

end Restriction
end Transfer
end Moment
end HigherReconstruction.D5Contact.Formal.Geometry
