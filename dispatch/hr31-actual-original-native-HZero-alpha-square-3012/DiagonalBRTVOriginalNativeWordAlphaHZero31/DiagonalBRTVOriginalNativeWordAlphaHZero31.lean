import HigherReconstruction.DiagonalBRTVNativeWordChainQuasiRead31
import HigherReconstruction.DiagonalBRTVSelectedCommonPerfInverse31
import HigherReconstruction.DiagonalBRTVSelectedNativeTateResolution31
import HigherReconstruction.DiagonalBRTVInputs

/-! An alternative provenance boundary in ordinary H⁰: it is sufficient
to compare the *one actual alpha* by a commuting marked square. No strict
cofibrant-model choice, whole category naturality, or old S inverse is
assumed. The native alpha inverse is independently computed. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Common
open CategoryTheory
open MvPowerSeries FormalDiagonalHessian DiagonalOrdinary DiagonalMixed DiagonalTower
open Characteristic.K.HExt.Polar BRTV PointRecovery.Morita
open BoundedCoh BoundedQuotient SYStalk.StalkBounded
variable {k R : Type} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {J : Type} [Fintype J] {w : P k J} {b : J → P k J}
variable (s : Fibre k R w) (h : w ∈ IsLocalRing.maximalIdeal (P k J)^2)
variable (hb : DiagonalMixed.Splits w b)
local notation "Kₚ" => nativePerfectK31 R
local notation "W" => nativeWordTable31 k Kₚ
local notation "Q꜀" => s.cokernel (PointRecovery.point hb)
local notation "Qᵣ" => Coh.residue R

def actualNativeSelectedAlphaHZero31 :
    (⟨object Q꜀⟩ : Table.OriginalHZeroObj31 W) ⟶ ⟨object Qᵣ⟩ :=
  Table.degreeZero (nativeWordChainCycle31 k Kₚ (SYStalk.SelectedFirstLocalization.selectedArrow s h hb))

theorem actualNativeSelectedAlpha_isIso31 (hw : w ≠ 0) :
    IsIso (actualNativeSelectedAlphaHZero31 s h hb) := by
  let f := SYStalk.SelectedFirstLocalization.selectedArrow s h hb
  have hp : (perfectCone31 R) f := by
    change Kₚ (chainCone31 (SYStalk.SelectedFirstLocalization.selectedArrow s h hb))
    rw [selectedPerfCone31_exact k s h hb]
    exact selectedNativeCone31_perfect_actual k s h hb hw
  let F := wordHZeroChainFunctor31 k Kₚ
  let G := nativeWordStandardHZeroFunctor31 k Kₚ
  letI : IsIso (F.map f) := wordHZeroChain_inverts_perfectCone31 k f hp
  have hh : IsIso (G.map (F.map f)) := inferInstance
  have hread := nativeWordStandardChain_read31 k Kₚ f
  change G.map (F.map f) = actualNativeSelectedAlphaHZero31 s h hb at hread
  exact hread ▸ hh

def actualOldSelectedAlphaHZero31 (S : Singularity k R) :
    (⟨S.coh.atModule Q꜀⟩ : Table.OriginalHZeroObj31 S.model.dg) ⟶ ⟨S.coh.atModule Qᵣ⟩ :=
  S.coh.fromMap (M:=Q꜀) (N:=Qᵣ) (s.comparison h hb)

structure OriginalSelectedWordAlphaHZeroProvenance31 (S : Singularity k R) where
  functor : Table.OriginalHZeroObj31 W ⥤ Table.OriginalHZeroObj31 S.model.dg
  cokerMark : functor.obj ⟨object Q꜀⟩ ≅ ⟨S.coh.atModule Q꜀⟩
  residueMark : functor.obj ⟨object Qᵣ⟩ ≅ ⟨S.coh.atModule Qᵣ⟩
  ordinaryAlpha :
    functor.map (actualNativeSelectedAlphaHZero31 s h hb) ≫ residueMark.hom =
      cokerMark.hom ≫ actualOldSelectedAlphaHZero31 s h hb S

theorem actualOldSelectedAlpha_invertible_of_native_square31 {S : Singularity k R}
    (N : OriginalSelectedWordAlphaHZeroProvenance31 s h hb S) (hw : w ≠ 0) :
    S.model.dg.Invertible (S.coh.fromMap (M:=Q꜀) (N:=Qᵣ) (s.comparison h hb)) := by
  let a := actualNativeSelectedAlphaHZero31 s h hb
  letI : IsIso a := actualNativeSelectedAlpha_isIso31 s h hb hw
  let I := N.cokerMark.symm.trans ((asIso (N.functor.map a)).trans N.residueMark)
  have eq : I.hom = actualOldSelectedAlphaHZero31 s h hb S := by
    change N.cokerMark.inv ≫ (N.functor.map (actualNativeSelectedAlphaHZero31 s h hb) ≫
      N.residueMark.hom) = actualOldSelectedAlphaHZero31 s h hb S
    rw [N.ordinaryAlpha, ← Category.assoc, N.cokerMark.inv_hom_id, Category.id_comp]
  exact ⟨I.inv, eq ▸ I.hom_inv_id, eq ▸ I.inv_hom_id⟩

#print axioms actualNativeSelectedAlphaHZero31
#print axioms actualNativeSelectedAlpha_isIso31
#print axioms OriginalSelectedWordAlphaHZeroProvenance31
#print axioms actualOldSelectedAlpha_invertible_of_native_square31
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Common
end
