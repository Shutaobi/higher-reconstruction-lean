import D5GeoKMOriginalResidualGraphPivotOverlap
import D5GeoKMUniversalResidualOverlapOpens
import Mathlib.AlgebraicGeometry.OpenImmersion

/-! The actual affine graph overlap, not merely Spec of a candidate ring,
maps by an open immersion to its true universal residual pivot.  The
image in each of the two pivots is the original principal ratio open.
The assertion is local over the old v-chart, not a construction of the
whole X_c or an identification of the sixth chart. -/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient
universe u
open W4Universal UniversalResidual AlgebraicGeometry CategoryTheory
open scoped BigOperators
variable (K : Type u) [Field K]

abbrev LocalGraphQuot [CharZero K] (r : Fin 5) (J : Finset (Fin 4)) :=
  AmbientOverlap K J ⧸ RingHom.ker (localizedGraphGamma K r J)

def actualGraphOverlapAffineIso [CharZero K] (r : Fin 5) (J : Finset (Fin 4)) :
    Spec (.of (LocalGraphQuot K r J)) ≅ Spec (.of (SwitchedPivot K r J)) := by
  let e := actualGraphOverlap_is_switchedChart K r J
  haveI : IsIso (CommRingCat.ofHom e.symm.toRingHom) :=
    inferInstanceAs (IsIso e.toCommRingCatIso.inv)
  exact asIso (Spec.map (CommRingCat.ofHom e.symm.toRingHom))

def pivotGraphOverlapOpen (r : Fin 5) (J : Finset (Fin 4)) :
    Spec (.of (SwitchedPivot K r J)) ⟶ Spec (.of (EAt K r)) :=
  Spec.map (CommRingCat.ofHom (openSwitchedPivot K r J))

theorem pivotGraphOverlapOpen_isOpenImmersion (r : Fin 5) (J : Finset (Fin 4)) :
    IsOpenImmersion (pivotGraphOverlapOpen K r J) :=
  IsOpenImmersion.of_isLocalization (S := SwitchedPivot K r J) (pivotSwitchDenominator K r J)

def actualGraphOverlapOpen [CharZero K] (r : Fin 5) (J : Finset (Fin 4)) :
    Spec (.of (LocalGraphQuot K r J)) ⟶ Spec (.of (EAt K r)) :=
  (actualGraphOverlapAffineIso K r J).hom ≫ pivotGraphOverlapOpen K r J

theorem actualGraphOverlapOpen_isOpenImmersion [CharZero K] (r : Fin 5) (J : Finset (Fin 4)) :
    IsOpenImmersion (actualGraphOverlapOpen K r J) := by
  letI : IsOpenImmersion (pivotGraphOverlapOpen K r J) :=
    pivotGraphOverlapOpen_isOpenImmersion K r J
  unfold actualGraphOverlapOpen
  infer_instance

theorem pivotGraphOverlapOpen_range (r : Fin 5) (J : Finset (Fin 4)) :
    Set.range (pivotGraphOverlapOpen K r J).base =
      PrimeSpectrum.basicOpen (pivotSwitchDenominator K r J) :=
  PrimeSpectrum.localization_away_comap_range (SwitchedPivot K r J) (pivotSwitchDenominator K r J)

theorem pivotSwitchDenominator_basicOpen (r : Fin 5) (J : Finset (Fin 4))
    (x : PrimeSpectrum (EAt K r)) :
    x ∈ PrimeSpectrum.basicOpen (pivotSwitchDenominator K r J) ↔
      ∀ j ∈ J, x ∈ PrimeSpectrum.basicOpen (projectiveValueAt K r j) := by
  simp only [pivotSwitchDenominator, switchDenominator, map_prod, ambientResidualRead_X]
  induction J using Finset.induction_on with
  | empty => simp
  | @insert j J hj ih =>
    rw [Finset.prod_insert hj, PrimeSpectrum.basicOpen_mul]
    change (_ ∧ _) ↔ _
    rw [ih]
    constructor
    · rintro ⟨h₁, h₂⟩ k hk
      rcases Finset.mem_insert.mp hk with e | h
      · subst k
        exact h₁
      · exact h₂ k h
    · intro h
      exact ⟨h j (Finset.mem_insert_self _ _), fun k hk => h k (Finset.mem_insert_of_mem hk)⟩

theorem original_right_pivot_image (r s : Fin 5) (hrs : r < s) :
    Set.range (pivotGraphOverlapOpen K r (changingSlots r s)).base =
      PrimeSpectrum.basicOpen (projectiveValueAt K r (lastChangedRatio s)) := by
  rw [pivotGraphOverlapOpen_range]
  ext x
  change x ∈ PrimeSpectrum.basicOpen (pivotSwitchDenominator K r (changingSlots r s)) ↔ _
  rw [pivotSwitchDenominator_basicOpen]
  have h := old_right_pivot_overlap K r s hrs (RingHom.id (EAt K r)) x
  simp only [RingHom.id_apply] at h
  constructor
  · intro hx
    exact h.mp (fun j hr hs => hx j ((mem_changingSlots r s j).mpr ⟨hr, hs⟩))
  · intro hx j hj
    have e := (mem_changingSlots r s j).mp hj
    exact h.mpr hx j e.1 e.2

theorem original_left_pivot_image (r s : Fin 5) (hrs : r < s) :
    Set.range (pivotGraphOverlapOpen K s (changingSlots r s)).base =
      PrimeSpectrum.basicOpen (projectiveValueAt K s (firstChangedRatio r s hrs)) := by
  rw [pivotGraphOverlapOpen_range]
  ext x
  change x ∈ PrimeSpectrum.basicOpen (pivotSwitchDenominator K s (changingSlots r s)) ↔ _
  rw [pivotSwitchDenominator_basicOpen]
  have h := old_left_pivot_overlap K r s hrs (RingHom.id (EAt K s)) x
  simp only [RingHom.id_apply] at h
  constructor
  · intro hx
    exact h.mp (fun j hr hs => hx j ((mem_changingSlots r s j).mpr ⟨hr, hs⟩))
  · intro hx j hj
    have e := (mem_changingSlots r s j).mp hj
    exact h.mpr hx j e.1 e.2

#print axioms actualGraphOverlapAffineIso
#print axioms actualGraphOverlapOpen_isOpenImmersion
#print axioms pivotGraphOverlapOpen_range
#print axioms pivotSwitchDenominator_basicOpen
#print axioms original_right_pivot_image
#print axioms original_left_pivot_image

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient
