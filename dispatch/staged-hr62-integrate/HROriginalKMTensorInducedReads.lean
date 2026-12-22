import HROriginalKMTensorPrincipalTransport

/-! The base and chart injections read identically under the
tensor-induced map.  These are useful when a fixed target's
same map was defined by its categorical pushout. -/

open scoped TensorProduct
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTensorInducedReads

open HROriginalKMTensorUniversalTools HROriginalKMTensorPrincipalTransport
universe u
variable (R S E F : Type u) [CommRing R] [CommRing S] [CommRing E] [CommRing F]
variable [Algebra R S] [Algebra R E] [Algebra R F]
variable (b : E →+* F) (h : b.comp (algebraMap R E) = algebraMap R F)

theorem tensorInduced_map_reads_left (z : S) :
    tensorInduced_map R S E F b h (tensorLeftRing R S E z) = tensorLeftRing R S F z := by
  unfold tensorInduced_map
  change Algebra.TensorProduct.map (AlgHom.id R S) _ (z ⊗ₜ[R] (1 : E)) = z ⊗ₜ[R] (1 : F)
  rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one]

theorem tensorInduced_map_reads_right (z : E) :
    tensorInduced_map R S E F b h (tensorRightRing R S E z) = tensorRightRing R S F (b z) := by
  unfold tensorInduced_map
  change Algebra.TensorProduct.map (AlgHom.id R S) _ ((1 : S) ⊗ₜ[R] z) = (1 : S) ⊗ₜ[R] b z
  rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]

#print axioms tensorInduced_map_reads_left
#print axioms tensorInduced_map_reads_right

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTensorInducedReads
