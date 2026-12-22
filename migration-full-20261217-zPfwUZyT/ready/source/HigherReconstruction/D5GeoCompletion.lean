import HigherReconstruction.D5GeoRecognition
import HigherReconstruction.D5GeoAdicClosed
import HigherReconstruction.D5GeoDiskFinite

/-!
# The completed local equation is the actual flat base change

The map D = K[[t]][X,Y,Z]/(H) → R_c on the right has been fixed on
all four coordinates, not selected up to an unspecified automorphism.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Affine
open GenericDoubleRoot Weyl Singular
variable {K : Type*} [Field K]

variable [CharZero K] (c : K)

def morphism : Surface c →+* Local.BaseRing c :=
  Jets.descend (embed_relation c)

theorem morphism_mk (u : Poly K) :
    morphism c (Ideal.Quotient.mk _ u) = Ideal.Quotient.mk _ (embed u) := rfl

theorem morphism_coordinate (i : V) :
    morphism c (Ideal.Quotient.mk _ (coord i)) =
      Ideal.Quotient.mk _ (MvPowerSeries.X i) := by rw [morphism_mk,embed_coord]

theorem morphism_disk (u : Base K) :
    morphism c (Ideal.Quotient.mk _ (MvPolynomial.C u)) =
      Ideal.Quotient.mk _ (Section.axis u) := by rw [morphism_mk,embed_C];rfl

scoped instance surfaceAlgebra : Algebra (Surface c) (Local.BaseRing c) :=
  (morphism c).toAlgebra

theorem algebra_map : algebraMap (Surface c) (Local.BaseRing c) = morphism c := rfl

theorem recognized : Jets.Recognizes (closed c) (maximal c)
    (algebraMap (Surface c) (Local.BaseRing c)) :=
  Jets.quotients (I:=origin K) (J:=ordinary K) ⟨embed_strict,embed_dense⟩ (embed_relation c)

def atOrder (n : ℕ) := (recognized c).stage n

theorem atOrder_apply (n : ℕ) (u : Surface c) :
    atOrder c n (Ideal.Quotient.mk _ u) = Ideal.Quotient.mk _ (morphism c u) := rfl

def completion : AdicCompletion (closed c) (Surface c) ≃ₐ[Surface c] Local.BaseRing c :=
  letI := complete_germ c
  (recognized c).equivalence

theorem completion_apply (u : Surface c) :
    completion c (algebraMap _ _ u) = morphism c u := (completion c).commutes u

set_option maxHeartbeats 600000 in
theorem completion_jet (x : AdicCompletion (closed c) (Surface c)) (n : ℕ) :
    Ideal.Quotient.mk _ (completion c x) = atOrder c n (AdicCompletion.evalₐ (closed c) n x) := by
  letI := complete_germ c
  exact (recognized c).equivalence_eval n x

theorem flat : Module.Flat (Surface c) (Local.BaseRing c) :=
  letI := surface_noetherian c
  Module.Flat.of_linearEquiv (completion c).symm.toLinearEquiv

end Affine

end HigherReconstruction.D5Contact.Formal.Geometry
