import HigherReconstruction.D5GeoCompletion

/-! The same original four-variable ambient is the adic completion of
the original polynomial ambient over the actual one-parameter disk.
This is the pre-quotient version of the established strict/dense
embedding; the map on original coordinates is literally Affine.embed. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine
open OrdinaryFamilyJet Singular
universe u
variable (K : Type u) [Field K]

def originalFormalAmbientAlgebra : Algebra (Poly K) (S K) :=
  (embed (K := K)).toAlgebra

def originalFormalAmbientCompletion :
    letI := originalFormalAmbientAlgebra K
    AdicCompletion (origin K) (Poly K) ≃ₐ[Poly K] S K := by
  letI := originalFormalAmbientAlgebra K
  letI : IsAdicComplete (ordinary K) (S K) := complete
  let h : Jets.Recognizes (origin K) (ordinary K) (algebraMap (Poly K) (S K)) :=
    ⟨embed_strict, embed_dense⟩
  exact h.equivalence

theorem originalFormalAmbientCompletion_read (p : Poly K) :
    originalFormalAmbientCompletion K (algebraMap (Poly K)
      (AdicCompletion (origin K) (Poly K)) p) = embed p := by
  letI := originalFormalAmbientAlgebra K
  exact (originalFormalAmbientCompletion K).commutes p

#print axioms originalFormalAmbientCompletion
#print axioms originalFormalAmbientCompletion_read
end HigherReconstruction.D5Contact.Formal.Geometry.Affine
