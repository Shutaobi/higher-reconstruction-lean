import HigherReconstruction.D5GeoCompletedChartEndomorphism

/-! Keep the actual right coefficient action on the pulled-back
endomorphisms. This is the structural map z ↦ 1 ⊗ z, not an action
transported from the desired comparison isomorphism. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
open scoped TensorProduct
open Module
universe u
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 300000
variable {U : Type u} [CommRing U] (Z T : Type u) [CommRing Z] [CommRing T]
  [Algebra U Z] [Algebra U T] (V : Type u) [AddCommGroup V] [Module T V]

def pulledCoefficients : Algebra Z (End (T ⊗[U] Z) ((T ⊗[U] Z) ⊗[T] V)) :=
  Algebra.compHom _ (Algebra.TensorProduct.includeRight : Z →ₐ[U] T ⊗[U] Z).toRingHom

variable [Module U V] [IsScalarTower U T V] [Module.Finite T V] [Module.Projective T V]

def chartEndAlg :
    letI := pulledCoefficients (U:=U) Z T V
    Z ⊗[U] End T V ≃ₐ[Z] End (T ⊗[U] Z) ((T ⊗[U] Z) ⊗[T] V) := by
  letI := pulledCoefficients (U:=U) Z T V
  refine { chartEnd (B:=U) Z T V with commutes' := ?_ }
  intro z
  change LinearMap.tensorProductEnd T (T ⊗[U] Z) V
    (((1:T) ⊗ₜ[U] z) ⊗ₜ[T] (1:End T V)) =
    algebraMap (T ⊗[U] Z) (End (T ⊗[U] Z) ((T ⊗[U] Z) ⊗[T] V)) ((1:T) ⊗ₜ[U] z)
  rw [end_tmul,LinearMap.baseChange_one,Algebra.algebraMap_eq_smul_one]

theorem chartEndAlg_marked (g : End T V) (r : T ⊗[U] Z) (v : V) :
    letI := pulledCoefficients (U:=U) Z T V
    chartEndAlg (U:=U) Z T V ((1:Z) ⊗ₜ[U] g) (r ⊗ₜ[T] v) = r ⊗ₜ[T] g v :=
  chartEnd_original_apply (B:=U) Z T V g r v

#print axioms chartEndAlg
#print axioms chartEndAlg_marked
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
