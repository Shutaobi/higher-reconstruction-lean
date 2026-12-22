import D5GeoKMAffineGraphClosureUniversal

/-! Affine schematic closure, presented using a given identified quotient
ring rather than rebuilding its carrier. The exact dense kernel equality
is essential; an arbitrary closed factor does not satisfy this interface. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.ActualGraphCut
universe u
variable {P Q D : Type u} [CommRing P] [CommRing Q] [CommRing D]
variable (q : P →+* Q) (d : Q →+* D)
variable (hk : RingHom.ker (d.comp q) = RingHom.ker q)
variable (I : Ideal P) (g : P ⧸ I →+* D) (hg : g.comp (Ideal.Quotient.mk I) = d.comp q)

def closedFactor_to_givenChart : P ⧸ I →+* Q :=
  Ideal.Quotient.lift I q (fun x hx => RingHom.mem_ker.mp
    (show x ∈ RingHom.ker q from by
      rw [← hk]
      exact closedFactor_ideal_le (d.comp q) I g hg hx))

theorem closedFactor_to_givenChart_ambient :
    (closedFactor_to_givenChart q d hk I g hg).comp (Ideal.Quotient.mk I) = q := by
  apply RingHom.ext
  intro x
  change closedFactor_to_givenChart q d hk I g hg (Ideal.Quotient.mk I x) = q x
  simp only [closedFactor_to_givenChart, Ideal.Quotient.lift_mk]

theorem closedFactor_to_givenChart_dense :
    d.comp (closedFactor_to_givenChart q d hk I g hg) = g := by
  apply Ideal.Quotient.ringHom_ext
  apply RingHom.ext
  intro x
  change d (closedFactor_to_givenChart q d hk I g hg (Ideal.Quotient.mk I x)) =
    g (Ideal.Quotient.mk I x)
  have hmk : closedFactor_to_givenChart q d hk I g hg (Ideal.Quotient.mk I x) = q x :=
    DFunLike.congr_fun (closedFactor_to_givenChart_ambient q d hk I g hg) x
  rw [hmk]
  exact (DFunLike.congr_fun hg x).symm

include hk hg in
theorem closedFactor_to_givenChart_unique :
    ∃! h : P ⧸ I →+* Q, h.comp (Ideal.Quotient.mk I) = q ∧ d.comp h = g := by
  refine ⟨closedFactor_to_givenChart q d hk I g hg,
    ⟨closedFactor_to_givenChart_ambient q d hk I g hg,
      closedFactor_to_givenChart_dense q d hk I g hg⟩, ?_⟩
  intro h hh
  apply Ideal.Quotient.ringHom_ext
  exact hh.1.trans (closedFactor_to_givenChart_ambient q d hk I g hg).symm

#print axioms closedFactor_to_givenChart_ambient
#print axioms closedFactor_to_givenChart_dense
#print axioms closedFactor_to_givenChart_unique
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.ActualGraphCut
