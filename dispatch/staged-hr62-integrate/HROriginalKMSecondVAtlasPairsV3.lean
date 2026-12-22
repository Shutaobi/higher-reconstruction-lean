import HROriginalKMSecondPivotOriented
import HROriginalKMSecondPivotSpec

/-!
All ordered pairs for the actual five v-side second-graph covers.
The pair overlap is the Spec of the actual product denominator,
and its transition uses the exact same marked ratio read. Its two maps
to the actual old v-chart agree, not just their underlying points.
-/

open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalSecondVAtlasPairs

open W4Universal UniversalResidual
open HROriginalSecondPivotBands HROriginalSecondPivotUnion HROriginalSecondPivotOriented
open HROriginalSecondPivotSpec
universe u
variable (K : Type u) [Field K]

abbrev vAtlasChart (i : Fin 5) : Scheme.{u} := Spec (.of (EAt K i))
abbrev vAtlasPair (i j : Fin 5) : Scheme.{u} := Spec (.of (SwitchedPivot K i (slotBand i j)))

def vAtlasF (i j : Fin 5) : vAtlasPair K i j ⟶ vAtlasChart K i := pivotOpen K i (slotBand i j)

theorem vAtlasF_open (i j : Fin 5) : IsOpenImmersion (vAtlasF K i j) :=
  IsOpenImmersion.of_isLocalization (S := SwitchedPivot K i (slotBand i j))
    (pivotSwitchDenominator K i (slotBand i j))

theorem vAtlasF_id_iso (i : Fin 5) : IsIso (vAtlasF K i i) := by
  letI := vAtlasF_open K i i
  have h₁ : Set.range (vAtlasF K i i).base =
      (↑(PrimeSpectrum.basicOpen (pivotSwitchDenominator K i (slotBand i i))) : Set (PrimeSpectrum (EAt K i))) :=
    PrimeSpectrum.localization_away_comap_range (SwitchedPivot K i (slotBand i i))
      (pivotSwitchDenominator K i (slotBand i i))
  let idX : vAtlasChart K i ⟶ vAtlasChart K i := 𝟙 _
  letI : IsOpenImmersion idX := inferInstanceAs (IsOpenImmersion (𝟙 (vAtlasChart K i)))
  have h : Set.range (vAtlasF K i i).base = Set.range idX.base := by
    rw [h₁, slotBand_self]
    simp [idX, pivotSwitchDenominator, switchDenominator]
  let e := IsOpenImmersion.isoOfRangeEq (vAtlasF K i i) idX h
  have he : e.hom ≫ idX = vAtlasF K i i :=
    IsOpenImmersion.isoOfRangeEq_hom_fac (vAtlasF K i i) idX h
  have eh : e.hom = vAtlasF K i i := by simpa only [idX, Category.comp_id] using he
  rw [← eh]
  infer_instance

variable [CharZero K]

private theorem vPair_flipSlots (i j : Fin 5) : slotBand j i ⊆ slotBand i j := by
  rw [slotBand_symm j i]

def vAtlasTRing (i j : Fin 5) : SwitchedPivot K j (slotBand j i) →+* SwitchedPivot K i (slotBand i j) :=
  originalOrientRead K j i (slotBand j i) (slotBand i j) (fun _ h => h) (vPair_flipSlots i j)

theorem vAtlasTRing_dense (i j : Fin 5) (a : SwitchedPivot K j (slotBand j i)) :
    localizedResidualSigma K i (slotBand i j) (vAtlasTRing K i j a) =
      localizedResidualSigma K j (slotBand j i) a :=
  originalOrientRead_dense K j i (slotBand j i) (slotBand i j) (fun _ h => h) (vPair_flipSlots i j) a

def vAtlasT (i j : Fin 5) : vAtlasPair K i j ⟶ vAtlasPair K j i :=
  Spec.map (CommRingCat.ofHom (vAtlasTRing K i j))

theorem vAtlasT_id (i : Fin 5) : vAtlasT K i i = 𝟙 _ := by
  have h : vAtlasTRing K i i = RingHom.id (SwitchedPivot K i (slotBand i i)) :=
    originalOrientRead_id K i (slotBand i i) (fun _ h => h)
  rw [vAtlasT, h]
  exact Spec.map_id _

private theorem pivot_localized_read_old (i : Fin 5) (J : Finset (Fin 4)) (a : OldVChart K) :
    localizedResidualSigma K i J (openSwitchedPivot K i J (oldToResidual K i a)) = oldVOpen K a := by
  rw [localizedResidualSigma_read]
  exact DFunLike.congr_fun (oldV_all_residual_comp K i) a

theorem vAtlasT_same_oldV (i j : Fin 5) :
    vAtlasT K i j ≫ vAtlasF K j i ≫ pivotToV K j = vAtlasF K i j ≫ pivotToV K i := by
  have h : (vAtlasTRing K i j).comp ((openSwitchedPivot K j (slotBand j i)).comp (oldToResidual K j)) =
      (openSwitchedPivot K i (slotBand i j)).comp (oldToResidual K i) := by
    apply RingHom.ext
    intro a
    apply localizedResidualSigma_injective K i (slotBand i j)
    change localizedResidualSigma K i (slotBand i j)
      (vAtlasTRing K i j (openSwitchedPivot K j (slotBand j i) (oldToResidual K j a))) =
      localizedResidualSigma K i (slotBand i j) (openSwitchedPivot K i (slotBand i j) (oldToResidual K i a))
    rw [vAtlasTRing_dense, pivot_localized_read_old, pivot_localized_read_old]
  simp only [vAtlasT, vAtlasF, pivotOpen, pivotToV, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h]

#print axioms vAtlasF_open
#print axioms vAtlasF_id_iso
#print axioms vAtlasTRing_dense
#print axioms vAtlasT_id
#print axioms vAtlasT_same_oldV

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalSecondVAtlasPairs
