import D5ActualTransportIsoFrameRestrictions
import D5ActualChartFreeRetractLocalization

/-! Transport the inclusion and projection of the chosen original
local frame along the actual structure-ring isomorphism, using the
same sections of the same old bundle. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u v
variable {X Y : Scheme.{u}} (ε : X ≅ Y) {T : Y.Modules} {U : Y.Opens} {I : Type v}
variable (F : NativeActualChartFreeRetract T U I)

def nativeActualTransportFrameInclusion (W : X.Opens) (h : ε.inv ⁻¹ᵁ W ≤ U) :
    chartSections W ((nativeActualBundleTransportAlongIso ε).obj T) →ₗ[chartRing W] (I → chartRing W) := by
  let E := nativeActualIsoAppRingEquiv ε W
  let f := F.inclusion (ε.inv ⁻¹ᵁ W) h
  refine { toFun := fun x k => E.symm (f x k), map_add' := ?_, map_smul' := ?_ }
  · intro x y
    funext k
    change E.symm (f (x + y) k) = E.symm (f x k) + E.symm (f y k)
    rw [map_add, Pi.add_apply, map_add]
  · intro r x
    funext k
    let z : chartSections (ε.inv ⁻¹ᵁ W) T := x
    change E.symm (f (E r • z) k) = r * E.symm (f z k)
    rw [map_smul, Pi.smul_apply, smul_eq_mul, map_mul, E.symm_apply_apply]

def nativeActualTransportFrameProjection (W : X.Opens) (h : ε.inv ⁻¹ᵁ W ≤ U) :
    (I → chartRing W) →ₗ[chartRing W] chartSections W ((nativeActualBundleTransportAlongIso ε).obj T) := by
  let E := nativeActualIsoAppRingEquiv ε W
  let f := F.projection (ε.inv ⁻¹ᵁ W) h
  refine { toFun := fun x => f (fun k => E (x k)), map_add' := ?_, map_smul' := ?_ }
  · intro x y
    change f (fun k => E (x k + y k)) = f (fun k => E (x k)) + f (fun k => E (y k))
    have hxy : (fun k => E (x k+y k)) = (fun k => E (x k)) + (fun k => E (y k)) :=
      funext fun k => E.map_add (x k) (y k)
    rw [hxy, map_add]
  · intro r x
    change f (fun k => E (r * x k)) = E r • f (fun k => E (x k))
    have hx : (fun k => E (r * x k)) = E r • (fun k => E (x k)) :=
      funext fun k => E.map_mul r (x k)
    rw [hx, map_smul]

#print axioms nativeActualTransportFrameInclusion
#print axioms nativeActualTransportFrameProjection
end HigherReconstruction.D5ActualAffine
end
