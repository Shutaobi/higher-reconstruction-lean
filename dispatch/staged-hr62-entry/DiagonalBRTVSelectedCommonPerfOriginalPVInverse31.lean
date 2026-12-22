import HigherReconstruction.DiagonalBRTVSelectedCommonPerfMarkedNaturality31
import HigherReconstruction.DiagonalBRTVOriginalPVMarkedCone31

/-! Equality in the original *specified* singularity table: the common
native source's inverse image coincides with the literal original PV
inverse. This uses a genuine ordinary marked comparison as input. It
does not infer that comparison from the fact that both maps invert. -/

noncomputable section
universe u v
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open CategoryTheory FormalDiagonalHessian PointRecovery PointRecovery.Morita
open BoundedCoh BoundedQuotient Projection SYStalk.StalkBounded
open HigherReconstruction.Periodic (Cat)
open Axis.MatrixBar.FirstJet
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {J : Type v} [Fintype J] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {O : Type (u+1)} {L : Cat.{u} O} [Cat.Enriched k L] {Z : Cat.DG k L} {K : O}
variable {A : Split k I J} {e : R ≃ₐ[k] Hyp A.potential}
variable (U : Raw A e Z K)

local notation "s₀" => Source.presentation A e
local notation "h₀" => A.normalized.chart.h
local notation "b₀" => A.normalized.chart.hb
local notation "M₀" => s₀.cokernel (point b₀)
local notation "N₀" => Coh.residue R
local notation "T₀" => Table.OriginalHZeroObj31 (U.singular.model.dg)

theorem selectedOriginalPVInvertible31 (nz : A.potential ≠ 0) :
    U.singular.model.dg.Invertible (selectedPVAlphaClass31 U) :=
  U.pv (parameters k I) (A.preserves_nonzero nz) h₀ _ b₀

def selectedOriginalPVInverse31 (nz : A.potential ≠ 0) :
    U.singular.model.dg.Hom (U.singular.coh.atModule N₀) (U.singular.coh.atModule M₀) 0 :=
  Classical.choose (selectedOriginalPVInvertible31 U nz)

theorem selectedOriginalPVInverse31_right (nz : A.potential ≠ 0) :
    U.singular.model.dg.comp (zero_add (0:ℤ)) (selectedPVAlphaClass31 U)
      (selectedOriginalPVInverse31 U nz) =
      U.singular.model.dg.ident (U.singular.coh.atModule N₀) :=
  (Classical.choose_spec (selectedOriginalPVInvertible31 U nz)).2

variable (G : SecondDerived31 R ⥤ T₀)
variable (η : CommonPerfOriginalStalkReadback31 k U.singular G)

theorem originalCommonPerfFromResolution31_eq_selectedPV (nz : A.potential ≠ 0)
    (res : ordinaryKernelFiniteResolution31 (s₀.comparison h₀ b₀)
      (selectedComparisonKernelFinite31 k s₀ h₀ b₀)) :
    (originalSelectedIsoFromResolution31 k s₀ h₀ b₀ U.singular G η res).hom = selectedPVAlphaClass31 U ∧
    (originalSelectedIsoFromResolution31 k s₀ h₀ b₀ U.singular G η res).inv = selectedOriginalPVInverse31 U nz :=
  ⟨originalSelectedIsoFromResolution31_hom k s₀ h₀ b₀ U.singular G η res,
    originalSelectedIsoFromResolution31_inv_unique k s₀ h₀ b₀ U.singular G η res
      (selectedOriginalPVInverse31 U nz) (selectedOriginalPVInverse31_right U nz)⟩

#print axioms selectedOriginalPVInvertible31
#print axioms selectedOriginalPVInverse31_right
#print axioms originalCommonPerfFromResolution31_eq_selectedPV
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
