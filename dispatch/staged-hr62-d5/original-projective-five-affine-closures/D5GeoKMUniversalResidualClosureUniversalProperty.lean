import D5GeoKMUniversalResidualAmbientGeneration
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-! The original five affine graph closures with two distinct checks:
the closed carrier is the closure of the actual dense graph, and the
scheme-theoretic closed quotient is characterized by its genuine
factorization property (maximal ideal through which that graph factors).
This is over the universal old chart before any completion. -/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual
universe u
open W4Universal Topology
variable (K : Type u) [Field K] [CharZero K]

theorem actual_residual_affine_closed_embedding (r : Fin 5) :
    IsClosedEmbedding (PrimeSpectrum.comap (ambientResidualRead K r)) :=
  PrimeSpectrum.isClosedEmbedding_comap_of_surjective _ _ (ambientResidual_surjective K r)

theorem actual_residual_affine_graph_carrier (r : Fin 5) :
    closure (Set.range (PrimeSpectrum.comap (ambientResidualActualGamma K r))) =
      Set.range (PrimeSpectrum.comap (ambientResidualRead K r)) := by
  rw [PrimeSpectrum.closure_range_comap, ambientResidual_actual_dense_kernel,
    PrimeSpectrum.range_comap_of_surjective _ _ (ambientResidual_surjective K r)]

theorem actual_residual_affine_graph_factor_iff (r : Fin 5) (I : Ideal (ResidualAmbient K)) :
    (∃! f : ResidualAmbient K ⧸ I →+* OldVDense K,
        f.comp (Ideal.Quotient.mk I) = ambientResidualActualGamma K r) ↔
      I ≤ RingHom.ker (ambientResidualRead K r) := by
  rw [← ambientResidual_actual_dense_kernel]
  constructor
  · rintro ⟨f, h, _⟩ a ha
    apply RingHom.mem_ker.mpr
    have hz : Ideal.Quotient.mk I a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ha
    have he := DFunLike.congr_fun h a
    change f (Ideal.Quotient.mk I a) = ambientResidualActualGamma K r a at he
    rw [hz, map_zero] at he
    exact he.symm
  · intro h
    let f : ResidualAmbient K ⧸ I →+* OldVDense K :=
      Ideal.Quotient.lift I (ambientResidualActualGamma K r) (fun a ha => RingHom.mem_ker.mp (h ha))
    have hf (a : ResidualAmbient K) :
        f (Ideal.Quotient.mk I a) = ambientResidualActualGamma K r a := by
      simp only [f, Ideal.Quotient.lift_mk]
    refine ⟨f, RingHom.ext hf, ?_⟩
    intro g hg
    apply Ideal.Quotient.ringHom_ext
    apply RingHom.ext
    intro a
    exact (DFunLike.congr_fun hg a).trans (hf a).symm

#print axioms actual_residual_affine_closed_embedding
#print axioms actual_residual_affine_graph_carrier
#print axioms actual_residual_affine_graph_factor_iff

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual
