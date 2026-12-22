import HigherReconstruction.DiagonalBRTVOriginalUniformGammaPVInclusion31
import HigherReconstruction.DiagonalBRTVOriginalSelectedAlphaEtaBoundary31

/-! The local, exact replacement for a global Γ/S marking when only PV
is needed: one boundary for each actual alpha with the original residue
mark fixed. All Γ-side inverses already exist independently of S.coh.PV.
The converse is an exact obstruction test, not the existence of any
previously fixed source normalization. -/

noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Common
open CategoryTheory
open D5Contact.Formal.Geometry FormalDiagonalHessian IsLocalRing ResidueDual.Node.Chart OneCurve.Four
open Characteristic.K.HExt.Polar BRTV
open PointRecovery PointRecovery.Morita
open HigherReconstruction.Periodic (Cat)
open FiniteQuotient
variable {I k R M : Type} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M]
  [CharZero k] [Fintype I] [DecidableEq I] [IsLocalRing R]
  [Module k M] [IsScalarTower k R M] [Module.Finite R M]
  {E : Equation k I R} {K : Cat.Perfect.{0,1} k} {m : Morse k}
  (D : Common E M K m)
set_option maxRecDepth 4700
attribute [local instance] Common.add Common.mod Common.finite
variable {J : Type} [Fintype J] {w : P k J}
variable (s : Fibre k R w)
private abbrev gammaPVProjection31 (D : Common E M K m) :=
  D.comparison.originalGammaInSing31 D.free.image
private abbrev cohomPVProjection31 (D : Common E M K m) :=
  D.comparison.originalSProjection31
local notation "𝒢" => gammaPVProjection31 D
local notation "𝒬" => cohomPVProjection31 D
local notation "K₀" => (⟨Coh.residue R⟩ : OriginalCohCat31 R)

def OriginalPVSquareAtAlpha31 : Prop :=
  ∀ (_ : Parameters k J) (_ : w ≠ 0)
    (h : w ∈ IsLocalRing.maximalIdeal (P k J)^2)
    (b : J → P k J) (hb : DiagonalMixed.Splits w b),
    ∃ (η : (𝒢).obj ⟨s.cokernel (point hb)⟩ ≅ (𝒬).obj ⟨s.cokernel (point hb)⟩),
      (𝒢).map (selectedCohAlpha31 s h hb) ≫ D.actualSelectedResidueEta31.hom =
        η.hom ≫ (𝒬).map (selectedCohAlpha31 s h hb)

private theorem squareSourceExists31 {C : Type*} [Category C] {A B X Y : C}
    (i : A ≅ B) (j : X ≅ Y) (t : B ≅ Y) :
    i.hom ≫ t.hom = (i.trans (t.trans j.symm)).hom ≫ j.hom := by
  change i.hom ≫ t.hom = (i.hom ≫ (t.hom ≫ j.inv)) ≫ j.hom
  simp only [CategoryTheory.Category.assoc, Iso.inv_hom_id, CategoryTheory.Category.comp_id]

private theorem rightIsoOfSquare31 {C : Type*} [Category C] {A B X Y : C}
    (i : A ≅ B) (t : B ≅ Y) (e : A ≅ X) (f : X ⟶ Y)
    (h : i.hom ≫ t.hom = e.hom ≫ f) : IsIso f := by
  let q := e.symm.trans (i.trans t)
  have g : q.hom = f := by
    change e.inv ≫ (i.hom ≫ t.hom) = f
    rw [h, ← CategoryTheory.Category.assoc, e.inv_hom_id, CategoryTheory.Category.id_comp]
  rw [← g]
  infer_instance

theorem original_pv_iff_actual_gamma_square31 :
    Koszul s D.comparison.singular ↔ OriginalPVSquareAtAlpha31 D s := by
  constructor
  · intro pv param hw h b hb
    let f := selectedCohAlpha31 s h hb
    let i := D.actualGammaInOriginalS_uniformPVIso31 s h hb hw
    have hi : IsIso ((𝒬).map f) :=
      (Table.originalHZero_isIso_iff31 D.comparison.singular.model.dg _).mpr
        (pv param hw h b hb)
    letI := hi
    let j := asIso ((𝒬).map f)
    exact ⟨i.trans (D.actualSelectedResidueEta31.trans j.symm),
      squareSourceExists31 i j D.actualSelectedResidueEta31⟩
  · intro natural param hw h b hb
    obtain ⟨η,q⟩ := natural param hw h b hb
    let i := D.actualGammaInOriginalS_uniformPVIso31 s h hb hw
    have hi : IsIso ((𝒬).map (selectedCohAlpha31 s h hb)) :=
      rightIsoOfSquare31 i D.actualSelectedResidueEta31 η _ q
    exact (Table.originalHZero_isIso_iff31 D.comparison.singular.model.dg _).mp hi

def OriginalPVBoundaryAtAlpha31 : Prop :=
  ∀ (_ : Parameters k J) (_ : w ≠ 0)
    (h : w ∈ IsLocalRing.maximalIdeal (P k J)^2)
    (b : J → P k J) (hb : DiagonalMixed.Splits w b),
    ∃ (η : (𝒢).obj ⟨s.cokernel (point hb)⟩ ≅ (𝒬).obj ⟨s.cokernel (point hb)⟩),
      ∃ u : (D.comparison.singular.model.dg.hom
        (D.comparison.includeΓ.obj (D.free.Γ (s.cokernel (point hb)).M))
        (D.comparison.singular.coh.atModule (Coh.residue R))).X (-1),
        (D.comparison.singular.model.dg.hom
          (D.comparison.includeΓ.obj (D.free.Γ (s.cokernel (point hb)).M))
          (D.comparison.singular.coh.atModule (Coh.residue R))).d (-1) u =
        D.comparison.originalGammaProjectionDefect31 D.free.image η D.actualSelectedResidueEta31
          (selectedCohAlpha31 s h hb)

theorem original_pv_iff_actual_gamma_boundary31 :
    Koszul s D.comparison.singular ↔ OriginalPVBoundaryAtAlpha31 D s := by
  rw [original_pv_iff_actual_gamma_square31 D s]
  constructor
  · intro square param hw h b hb
    obtain ⟨η,H⟩ := square param hw h b hb
    exact ⟨η,(D.comparison.originalGammaProjectionSquare31_iff_boundary D.free.image
      η D.actualSelectedResidueEta31 (selectedCohAlpha31 s h hb)).mp H⟩
  · intro bd param hw h b hb
    obtain ⟨η,H⟩ := bd param hw h b hb
    exact ⟨η,(D.comparison.originalGammaProjectionSquare31_iff_boundary D.free.image
      η D.actualSelectedResidueEta31 (selectedCohAlpha31 s h hb)).mpr H⟩

#print axioms original_pv_iff_actual_gamma_square31
#print axioms original_pv_iff_actual_gamma_boundary31
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Common
end
