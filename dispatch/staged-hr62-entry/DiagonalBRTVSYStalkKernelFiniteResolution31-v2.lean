import HigherReconstruction.DiagonalBRTVSYStalkOrdinaryConeKernelQuasi31
import HigherReconstruction.DiagonalBRTVNativeBoundedShiftOne31

/-! A witness of a finite projective resolution of the literal module
kernel gives a perfect representative for the actual cone. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.StalkBounded
open BoundedCoh CategoryTheory
open DiagonalTower (Chain Cover Quasi)
universe u
variable {R : Type u} [CommRing R] {M N : Coh R}
variable (f : M.M →ₗ[R] N.M) (hFin : Module.Finite R (LinearMap.ker f))
local notation "U₀" => object (ordinaryKernelCoh31 f hFin)

def ordinaryKernelFiniteResolution31 : Prop :=
  ∃ P : BoundedCoh R, NativeBoundedProjective31 P ∧
    ∃ a : Chain P.cochain (U₀).cochain, Quasi a

/-- The kernel stalk has zero differential, so its literal shift and
the degree -1 model used in the cone have the identical components. -/
def ordinaryKernelShiftBridge31 :
    Chain (shiftOne31 U₀).cochain (ordinaryKernelShift31 f hFin).cochain where
  app _ := LinearMap.id
  comm i x := by
    change (0 : (U₀).cochain.X (i+1+1)) =
      -((0 : (U₀).cochain.X (i+1) →ₗ[R] (U₀).cochain.X (i+1+1)) x)
    rw [LinearMap.zero_apply, neg_zero]

theorem ordinaryKernelShiftBridge31_cover :
    Cover (ordinaryKernelShiftBridge31 f hFin) := by
  constructor
  · intro i y
    exact ⟨y,rfl⟩
  · intro i x _ hx
    change x = 0 at hx
    exact ⟨0, (map_zero _).trans hx.symm, map_zero _⟩

theorem ordinaryStalkCone31_perfect_of_finite_resolution
    (honto : Function.Surjective f) (hRes : ordinaryKernelFiniteResolution31 f hFin) :
    nativePerfectK31 R (ordinaryStalkCone31 f) := by
  obtain ⟨P, hP, a, ha⟩ := hRes
  let b : shiftOne31 P ⟶ shiftOne31 U₀ := shiftOneMap31 a
  have h₁ : nativePerfectK31 R (shiftOne31 U₀) :=
    nativePerfectK31_of_quasi_from_projective (shiftOne31_projective hP) b (shiftOneMap31_quasi a ha)
  let e : shiftOne31 U₀ ⟶ ordinaryKernelShift31 f hFin := ordinaryKernelShiftBridge31 f hFin
  have h₂ : nativePerfectK31 R (ordinaryKernelShift31 f hFin) :=
    (nativePerfectK31_iff_of_quasi e (Cover.quasi (ordinaryKernelShiftBridge31_cover f hFin))).mp h₁
  exact (ordinaryStalkCone31_perfect_iff_kernelShift f hFin honto).mp h₂

#print axioms ordinaryKernelFiniteResolution31
#print axioms ordinaryKernelShiftBridge31
#print axioms ordinaryKernelShiftBridge31_cover
#print axioms ordinaryStalkCone31_perfect_of_finite_resolution
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.StalkBounded
end
