import HigherReconstruction.DiagonalBRTVCWSelectedNativeRightHZero31
import HigherReconstruction.DiagonalBRTVSYStalkFoldFirstTheta
import HigherReconstruction.DiagonalBRTVCWNativeConeSquareIso31
import HigherReconstruction.DiagonalBRTVCWOmegaConeInverseNaturality31

/-! Apply the actual cone square to the original Fold/entry comparison,
with the literal isoCok at the source and identity at the common
residue stalk. The entry cone is genuinely native perfect, and the
explicit full SY inverse class agrees under the same Fold arrow. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.SelectedSYNativeInverse31

open CategoryTheory BoundedCoh StalkBounded FoldFirstTheta
open DiagonalTower (Chain)
open DiagonalClasses (H cls onH)
open BoundedSingularHom (cochain CW73FirstDerivedHomInvariant31
  nativePerfect_full_epsilon31 nativePerfect_full_epsilon_d31)
open BoundedSingularPre (preFullChain)
open BoundedSingularPostStage (postFullChain31)
open OmegaNativeConeInverse31 (coneMarkedArrowChain31 coneSY_pεi_cycle31
  strictNativeConeIso_perfect31 coneSquare_inverse_HZero31)
open BoundedQuotient (selectedNativeCone31_perfect_actual)
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open DiagonalMixed CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalOrdinary DiagonalExterior
open FormalCoordinateErasure DiagonalCurved DiagonalRect DiagonalWeights DiagonalTower
open PointRecovery PointRecovery.Morita DiagonalRight KoszulExteriorCone
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R] [IsLocalRing R]
variable {I : Type u} [Fintype I] {F : P k I} {b : I → P k I}
variable (s : Fibre k R F) (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) (hb : Splits F b)
local notation "A₀" => object (s.cokernel (point hb))
local notation "E₀" => object (s.entryCok (Z2.fold (point hb)))
local notation "B₀" => object (Coh.residue R)
local notation "f₀" => ordinary (s.comparison h hb)
local notation "g₀" => BoundedCoh.ofChain (A:=E₀) (B:=B₀) (entryArrow s h hb)
local notation "Kg" => NativeCone31.cone (g₀).val (g₀).property

private theorem nativeConeArrow_from_actual_chain31 {X Y : BoundedCoh R} (a : X ⟶ Y) :
    coneMarkedArrowChain31 (BoundedCoh.ofChain (A:=X) (B:=Y) a).val
      (BoundedCoh.ofChain (A:=X) (B:=Y) a).property = a := by
  cases a
  rfl

theorem selectedFoldConeSquare_comm31 :
    (coneMarkedArrowChain31 (f₀).val (f₀).property : A₀ ⟶ B₀) ≫ 𝟙 B₀ =
      foldArrow s hb ≫ (coneMarkedArrowChain31 (g₀).val (g₀).property : E₀ ⟶ B₀) := by
  rw [Category.comp_id, selectedConeMarkedArrow_same31, nativeConeArrow_from_actual_chain31]
  exact selected_chain_through_fold s h hb

theorem selectedFoldEntryConePerfect31 (hF : F ≠ 0) : nativePerfectK31 R Kg := by
  apply (strictNativeConeIso_perfect31 (f₀).val (f₀).property (g₀).val (g₀).property
    (foldChainIso s hb) (Iso.refl B₀) (selectedFoldConeSquare_comm31 s h hb)).mp
  exact selectedNativeCone31_perfect_actual k s h hb hF

def selectedFoldEntrySYInverse31 (hCW : CW73FirstDerivedHomInvariant31 k R) (hF : F ≠ 0) :
    H (cochain k B₀ E₀) 0 :=
  cls (cochain k B₀ E₀) 0
    (coneSY_pεi_cycle31 k (g₀).val (g₀).property
      (nativePerfect_full_epsilon31 k R hCW Kg (selectedFoldEntryConePerfect31 k s h hb hF))
      (nativePerfect_full_epsilon_d31 k R hCW Kg (selectedFoldEntryConePerfect31 k s h hb hF)))

theorem selectedFullSY_inverse_through_fold31 (hCW : CW73FirstDerivedHomInvariant31 k R) (hF : F ≠ 0) :
    onH (postFullChain31 k (A:=B₀) (B:=A₀) (C:=E₀) (foldArrow s hb)) 0
      (selectedSYRightInverse31 k s h hb hCW hF) =
    onH (preFullChain k (A:=B₀) (B:=B₀) (C:=E₀) (Chain.id (B₀).cochain)) 0
      (selectedFoldEntrySYInverse31 k s h hb hCW hF) := by
  let Kf := NativeCone31.cone (f₀).val (f₀).property
  let hK := selectedNativeCone31_perfect_actual k s h hb hF
  let hK' := selectedFoldEntryConePerfect31 k s h hb hF
  unfold selectedSYRightInverse31 selectedFoldEntrySYInverse31
  exact coneSquare_inverse_HZero31 k (f₀).val (f₀).property (g₀).val (g₀).property
    (foldArrow s hb) (Chain.id (B₀).cochain) (selectedFoldConeSquare_comm31 s h hb) hCW hK
    (nativePerfect_full_epsilon31 k R hCW Kf hK) (nativePerfect_full_epsilon31 k R hCW Kg hK')
    (nativePerfect_full_epsilon_d31 k R hCW Kf hK) (nativePerfect_full_epsilon_d31 k R hCW Kg hK')

#print axioms selectedFoldConeSquare_comm31
#print axioms selectedFoldEntryConePerfect31
#print axioms selectedFullSY_inverse_through_fold31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.SelectedSYNativeInverse31
end
