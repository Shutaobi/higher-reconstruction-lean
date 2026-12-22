import HigherReconstruction.HR67SameFCanonicalFrame
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! On the same residue curve and scalar map, the section coordinates
of the two marked line objects rule out a sheaf isomorphism. The
coordinates are the named projective-line H⁰ reads, not a made-up
degree function on arbitrary sheaf modules. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
universe u
variable {k : Type u} [Field k] {C : Scheme.{u}}
  (ρ : C ⟶ Spec (CommRingCat.of k)) (LC : C.Modules)

theorem nativeSameFCurveNoTrivializationOfSectionCoordinates :
    letI : Module k (chartSections (⊤ : C.Opens) (nativeStructureModule C)) :=
      nativeSameFSectionsModule ρ ⊤ (nativeStructureModule C)
    letI : Module k (chartSections (⊤ : C.Opens) LC) :=
      nativeSameFSectionsModule ρ ⊤ LC
    (chartSections (⊤ : C.Opens) (nativeStructureModule C) ≃ₗ[k] k) →
    (chartSections (⊤ : C.Opens) LC ≃ₗ[k] (Fin 2 → k)) →
    ¬ Nonempty (nativeStructureModule C ≅ LC) := by
  letI : Module k (chartSections (⊤ : C.Opens) (nativeStructureModule C)) :=
    nativeSameFSectionsModule ρ ⊤ (nativeStructureModule C)
  letI : Module k (chartSections (⊤ : C.Opens) LC) :=
    nativeSameFSectionsModule ρ ⊤ LC
  intro sectionsO sectionsL h
  obtain ⟨e⟩ := h
  let compare : (Fin 2 → k) ≃ₗ[k] k :=
    (sectionsL.symm.trans (nativeSameFCanonicalFrame ρ e (⊤ : C.Opens))).trans sectionsO
  have hd : Module.finrank k (Fin 2 → k) = Module.finrank k k := compare.finrank_eq
  have h21 : (2 : ℕ) = 1 := by
    simpa only [Module.finrank_fin_fun, Module.finrank_self] using hd
  exact (by decide : (2 : ℕ) ≠ 1) h21

#print axioms nativeSameFCurveNoTrivializationOfSectionCoordinates
end HigherReconstruction.D5ActualAffine
end
