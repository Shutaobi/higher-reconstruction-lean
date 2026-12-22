import HROriginalKMOriginalVGraphToRawProjective

/-!
Every original raw ambient standard frame has its precise preimage
in the global original graph.  It is its own affine kernel cut,
with the literal quotient morphism, down to the native pullback.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalKMOriginalVGraphProjectivePullback

open W4Universal UniversalResidual HROriginalResidualAmbientFrameSlots HROriginalResidualAmbientNativeGlue
open HROriginalSecondOriginalVFrameCover HROriginalKMOriginalVGraphRawTriple HROriginalKMOriginalVGraphAmbientSquare
open HROriginalKMOriginalVGraphNativeGlue HROriginalKMOriginalVGraphToRawProjective
universe u
variable (K : Type u) [Field K] [CharZero K]

attribute [local instance] literalVGraphIncl_open literalVResidualAmbientIncl_open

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

theorem literalVGraphChart_is_preimage (g : Frame) :
    Set.range (literalVGraphIncl K g).base =
      (literalVGraphToRawProjective K).base ⁻¹' Set.range (literalVResidualAmbientIncl K g).base := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨(graphFrameToRawAmbient K g).base y, ?_⟩
    change (literalVResidualAmbientIncl K g).base ((graphFrameToRawAmbient K g).base y) =
      (literalVGraphToRawProjective K).base ((literalVGraphIncl K g).base y)
    rw [← Scheme.comp_base_apply, ← Scheme.comp_base_apply, literalVGraphToRawProjective_reads]
  · intro hx
    obtain ⟨f, y, hy⟩ := literalVGraphCover K x
    have hz : y ∈ Set.range (graphFrameF K f g).base := by
      rw [pullback_range _ _ _ _ (localVGraph_pastes_to_raw_frame K f g)]
      change ((literalVGraphIncl K f ≫ literalVGraphToRawProjective K).base) y ∈
        Set.range (literalVResidualAmbientIncl K g).base
      rw [Scheme.comp_base_apply, hy]
      exact hx
    obtain ⟨z, hz⟩ := hz
    let a := graphFrameT K f g ≫ graphFrameF K g f
    have hq := (literalVGraphPairPullback K f g).w
    refine ⟨a.base z, ?_⟩
    calc
      _ = (literalVGraphIncl K f).base ((graphFrameF K f g).base z) := by
        rw [← Scheme.comp_base_apply, ← Scheme.comp_base_apply]
        exact congrArg (fun p => p.base z) hq.symm
      _ = x := (congrArg (fun t : originalVFrameScheme K f => (literalVGraphIncl K f).base t) hz).trans hy

theorem literalVGraphChart_native_pullback (g : Frame) :
    IsPullback (literalVGraphIncl K g) (graphFrameToRawAmbient K g)
      (literalVGraphToRawProjective K) (literalVResidualAmbientIncl K g) := by
  let p := literalVGraphToRawProjective K
  let w := literalVResidualAmbientIncl K g
  let e := IsOpenImmersion.isoOfRangeEq (literalVGraphIncl K g) (pullback.fst p w) (by
    rw [IsOpenImmersion.range_pullback_fst_of_right]
    exact literalVGraphChart_is_preimage K g)
  have h₁ : e.hom ≫ pullback.fst p w = literalVGraphIncl K g :=
    IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  have hc : literalVGraphIncl K g ≫ p = graphFrameToRawAmbient K g ≫ w :=
    literalVGraphToRawProjective_reads K g
  have h₂ : e.hom ≫ pullback.snd p w = graphFrameToRawAmbient K g := by
    rw [← cancel_mono w, Category.assoc, ← pullback.condition, ← Category.assoc, h₁, hc]
  exact IsPullback.of_iso_pullback ⟨hc⟩ e h₁ h₂

#print axioms literalVGraphChart_is_preimage
#print axioms literalVGraphChart_native_pullback

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalKMOriginalVGraphProjectivePullback
