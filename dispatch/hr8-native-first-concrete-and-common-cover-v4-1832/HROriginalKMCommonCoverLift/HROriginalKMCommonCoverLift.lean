import Mathlib.AlgebraicGeometry.Gluing

/-!
# Glue an identified common open across the charts of the v-side second model

If each original chart over the base restricts cartesianly to the same
common W and its map into the glued scheme is the same j, that same W
is the global restriction. The proof computes its inverse-image open
using the actual cover and realizes the actual universal pullback, rather
than assuming the final global cartesian square.
-/

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Scheme.HROriginalKMCommonCoverLift

universe u v

noncomputable section

private theorem pullback_range {A B V W : Scheme.{u}} (p : A ⟶ V) (w : B ⟶ V)
    [IsOpenImmersion w] (a : W ⟶ A) (b : W ⟶ B) (h : IsPullback a b p w) :
    Set.range a.base = p.base ⁻¹' Set.range w.base := by
  let e := h.isoPullback
  have h₁ : e.hom ≫ pullback.fst p w = a := h.isoPullback_hom_fst
  have h₂ : e.inv ≫ a = pullback.fst p w := by rw [← h₁, e.inv_hom_id_assoc]
  calc
    Set.range a.base = Set.range (pullback.fst p w).base := by
      ext x
      constructor
      · rintro ⟨z, hz⟩
        refine ⟨e.hom.base z, ?_⟩
        rwa [← Scheme.comp_base_apply, h₁]
      · rintro ⟨z, hz⟩
        refine ⟨e.inv.base z, ?_⟩
        rwa [← Scheme.comp_base_apply, h₂]
    _ = _ := by
      rw [IsOpenImmersion.range_pullback_fst_of_right]
      rfl

variable {Y V W : Scheme.{u}}
variable (𝒰 : OpenCover.{v} Y) (p : Y ⟶ V) (w : W ⟶ V)
variable (j : W ⟶ Y) (i₀ : 𝒰.I₀) (a : (i : 𝒰.I₀) → W ⟶ 𝒰.X i)
variable (hLocal : ∀ i, IsPullback (a i) (𝟙 W) (𝒰.f i ≫ p) w)
variable (hGlue : ∀ i, a i ≫ 𝒰.f i = j)

include hLocal hGlue i₀ in
theorem actual_common_over : j ≫ p = w := by
  have h := (hLocal i₀).w
  rw [← Category.assoc, hGlue i₀, Category.id_comp] at h
  exact h

variable [IsOpenImmersion w]

include hLocal hGlue i₀ in
theorem actual_common_range :
    Set.range j.base = p.base ⁻¹' Set.range w.base := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨y, ?_⟩
    simpa only [Scheme.comp_base_apply] using
      (congrArg (fun f : W ⟶ V => f.base y) (actual_common_over 𝒰 p w j i₀ a hLocal hGlue)).symm
  · rintro ⟨z, hz⟩
    obtain ⟨i, y, hy⟩ := 𝒰.exists_eq x
    have hY : (𝒰.f i ≫ p).base y ∈ Set.range w.base := by
      refine ⟨z, ?_⟩
      rwa [Scheme.comp_base_apply, hy]
    have hRange := pullback_range (𝒰.f i ≫ p) w (a i) (𝟙 W) (hLocal i)
    have ha : y ∈ Set.range (a i).base := by
      rw [hRange]
      exact hY
    obtain ⟨q, hq⟩ := ha
    refine ⟨q, ?_⟩
    rw [← hGlue i, Scheme.comp_base_apply, hq]
    exact hy

variable [IsOpenImmersion j]

def actual_common_iso : W ≅ pullback p w :=
  IsOpenImmersion.isoOfRangeEq j (pullback.fst p w) (by
    rw [IsOpenImmersion.range_pullback_fst_of_right]
    exact actual_common_range 𝒰 p w j i₀ a hLocal hGlue)

theorem actual_common_fst :
    (actual_common_iso 𝒰 p w j i₀ a hLocal hGlue).hom ≫ pullback.fst p w = j :=
  IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

theorem actual_common_snd :
    (actual_common_iso 𝒰 p w j i₀ a hLocal hGlue).hom ≫ pullback.snd p w = 𝟙 W := by
  rw [← cancel_mono w, Category.assoc, ← pullback.condition, ← Category.assoc,
    actual_common_fst, actual_common_over 𝒰 p w j i₀ a hLocal hGlue, Category.id_comp]

include hLocal hGlue i₀ in
theorem actual_common_pullback : IsPullback j (𝟙 W) p w := by
  let E := actual_common_iso 𝒰 p w j i₀ a hLocal hGlue
  have h₁ : E.hom ≫ pullback.fst p w = j :=
    actual_common_fst 𝒰 p w j i₀ a hLocal hGlue
  have h₂ : E.hom ≫ pullback.snd p w = 𝟙 W :=
    actual_common_snd 𝒰 p w j i₀ a hLocal hGlue
  have h₁' : pullback.fst p w = E.inv ≫ j := by rw [← h₁, E.inv_hom_id_assoc]
  have h₂' : pullback.snd p w = E.inv := by
    have h := congrArg (fun m => E.inv ≫ m) h₂
    simpa only [← Category.assoc, E.inv_hom_id, Category.comp_id, Category.id_comp] using h
  refine (IsPullback.of_hasPullback p w).of_iso E.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ?_ ?_ ?_ ?_
  · simp [h₁']
  · simp [h₂']
  · simp
  · simp

end

end AlgebraicGeometry.Scheme.HROriginalKMCommonCoverLift

open AlgebraicGeometry.Scheme.HROriginalKMCommonCoverLift

#print axioms actual_common_over
#print axioms actual_common_range
#print axioms actual_common_fst
#print axioms actual_common_snd
#print axioms actual_common_pullback
