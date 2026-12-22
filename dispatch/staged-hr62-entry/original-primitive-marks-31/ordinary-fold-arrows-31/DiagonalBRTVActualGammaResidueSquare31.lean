import HigherReconstruction.DiagonalBRTVActualGammaScalarSquares31
import HigherReconstruction.DiagonalBRTVOriginalResidueEndCycle31

/-! The exact residue Γ/S comparison, on the supplied original mark.
The existing object match can be chosen, but no choice can repair a
failure of Γ to send an actual scalar endomorphism to that scalar. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models
open CategoryTheory
open D5Contact.Formal.Geometry ResidueDual.Node.Chart PointRecovery.Morita
open Characteristic.K.HExt.Polar BRTV FormalDiagonalHessian
open HigherReconstruction.Periodic (Cat)
open FiniteQuotient
variable {I k R : Type} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
  [DecidableEq I] [Fintype I] {E : Equation k I R} {Y : Cat.World.{0,1} k}
  {Γ : ∀ (N : Type) [AddCommGroup N] [Module R N] [Module.Finite R N], Y.O}
  (p : Models E Y Γ) (J : ExactImage R Y.G Γ)
variable {F : P k I} (s : Fibre k R F) (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2)
set_option maxHeartbeats 750000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000
local notation "𝒢" => p.originalGammaInSing31 J
local notation "𝒬" => p.originalSProjection31
local notation "K₀" => ((⟨Coh.residue R⟩ : OriginalCohCat31 R))

/-- Any ordinary endomorphism of the actual residue is a scalar. Its
square commutes at this mark exactly when the actual Γ sends each of
these scalar endomorphisms to that scalar multiple of its identity. -/
theorem originalGammaResidueSquare_iff_scalar31 (η : 𝒢.obj K₀ ≅ 𝒬.obj K₀) :
    (∀ (f : K₀ ⟶ K₀), 𝒢.map f ≫ η.hom = η.hom ≫ 𝒬.map f) ↔
      (∀ (a : k), 𝒢.map (originalGammaScalarMap31 K₀ a) =
        a • (𝟙 (𝒢.obj K₀) : 𝒢.obj K₀ ⟶ 𝒢.obj K₀)) := by
  constructor
  · intro H a
    exact (p.originalGammaProjection_scalarSquare_iff31 J K₀ η a).mp
      (H (originalGammaScalarMap31 K₀ a))
  · intro H f
    let a := originalResidueEndCoeff31 s h f
    have hf : f = originalGammaScalarMap31 K₀ a := originalResidueEnd_scalar31 s h f
    rw [hf]
    exact (p.originalGammaProjection_scalarSquare_iff31 J K₀ η a).mpr (H a)

/-- The exact same original residue objects do have an isomorphism,
by p.module; only the scalar law remains for residue naturality. -/
theorem originalGammaResidueSquare_exists_iff_scalar31 :
    (∃ η : 𝒢.obj K₀ ≅ 𝒬.obj K₀,
      ∀ (f : K₀ ⟶ K₀), 𝒢.map f ≫ η.hom = η.hom ≫ 𝒬.map f) ↔
      (∀ (a : k), 𝒢.map (originalGammaScalarMap31 K₀ a) =
        a • (𝟙 (𝒢.obj K₀) : 𝒢.obj K₀ ⟶ 𝒢.obj K₀)) := by
  constructor
  · rintro ⟨η,H⟩
    exact (p.originalGammaResidueSquare_iff_scalar31 J s h η).mp H
  · intro H
    obtain ⟨η⟩ := p.originalGammaProjection_object31 J K₀
    exact ⟨η,(p.originalGammaResidueSquare_iff_scalar31 J s h η).mpr H⟩

#print axioms originalGammaResidueSquare_iff_scalar31
#print axioms originalGammaResidueSquare_exists_iff_scalar31
end HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models
end
