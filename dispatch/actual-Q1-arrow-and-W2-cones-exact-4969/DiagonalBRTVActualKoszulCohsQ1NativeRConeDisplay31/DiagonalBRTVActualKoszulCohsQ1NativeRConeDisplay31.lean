import HigherReconstruction.DiagonalBRTVActualKoszulCohsFirstDrinfeldRProjectiveRead31

/-! Every actual Q₁ degree-zero arrow has a native R-arrow representative
and a same genuinely projective K lift. The transported cone label is
perfect exactly for the same second denominator class. This supplies
the object behind a displayed cone; no dg pretriangulation is assumed
to follow merely from the ordinary equivalence. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh KoszulBounded31 PointRecovery.Morita
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
variable (Q₁ : ActualKoszulCohsFirstDrinfeldLiftModel31 F)
variable (a : Affine F)
variable (h₁ : (actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q₁).IsLocalization
  (actualKoszulCohsHZeroQuasi31 F))
set_option maxRecDepth 4300

structure ActualKoszulCohsQ1NativeRConeDisplay31 {X Y : Table.OriginalHZeroObj31 Q₁.dg} (f : X ⟶ Y) where
  left : BoundedCoh R
  right : BoundedCoh R
  native : left ⟶ right
  resolved : NativeKoszulProjectiveArrowLift31 (nativeKoszulHom31 s native)
  originalArrow : Arrow.mk ((actualKoszulCohsFirstDrinfeldProjectiveIn31 Q₁).map
    (show resolved.left ⟶ resolved.right from resolved.arrow)) ≅ Arrow.mk f
  nativeArrow : Arrow.mk ((qAc R).map native) ≅ Arrow.mk
    ((actualKoszulCohsFirstDrinfeldToREquiv31 s Q₁ a h₁).functor.map f)
  nativeCone : (actualKoszulCohsFirstDrinfeldToREquiv31 s Q₁ a h₁).functor.obj
    ((actualKoszulCohsFirstDrinfeldProjectiveIn31 Q₁).obj (nativeKoszulProjectiveArrowCone31 resolved)) ≅
      (qAc R).obj (chainCone31 native)

theorem actualKoszulCohsQ1NativeRConeDisplay_exists31 {X Y : Table.OriginalHZeroObj31 Q₁.dg} (f : X ⟶ Y) :
    Nonempty (ActualKoszulCohsQ1NativeRConeDisplay31 s Q₁ a h₁ f) := by
  let E := actualKoszulCohsFirstDrinfeldToREquiv31 s Q₁ a h₁
  obtain ⟨A,B,g,⟨eg⟩⟩ := derived_arrow_iso_native31 (E.functor.map f)
  obtain ⟨r⟩ := nativeKoszulProjectiveArrowLift_actual31 a (nativeKoszulHom31 s g)
  let e := actualKoszulCohsFirstDrinfeldRProjectiveArrowIso31 Q₁ a h₁ s g r ≪≫ eg
  exact ⟨⟨A,B,g,r,originalReflectArrowIso31 E.functor e,eg,
    actualKoszulCohsFirstDrinfeldRProjectiveConeIso31 Q₁ a h₁ s g r⟩⟩

theorem actualKoszulCohsQ1NativeRConeDisplay_perf_iff31
    {X Y : Table.OriginalHZeroObj31 Q₁.dg} {f : X ⟶ Y}
    (w : ActualKoszulCohsQ1NativeRConeDisplay31 s Q₁ a h₁ f) :
    actualKoszulCohsSecondDrinfeldNativeW31 s Q₁ a h₁ f ↔
      nativeKoszulPerfectProjectiveLabel31 s (nativeKoszulProjectiveArrowCone31 w.resolved) := by
  rw [actualKoszulCohsSecondDrinfeldNativeW_eq_cone31 s Q₁ a h₁,
      actualKoszulCohsSecondDrinfeldPerfectLabel_iff31 s Q₁ a h₁]
  obtain ⟨e₀⟩ := nativeDerivedCone_iso_native31 w.native
  obtain ⟨e₁⟩ := nativeDerivedCone_iso31 w.nativeArrow
  exact (firstDerivedPerfect31_iff_of_iso (w.nativeCone ≪≫ e₀ ≪≫ e₁)).symm

#print axioms actualKoszulCohsQ1NativeRConeDisplay_exists31
#print axioms actualKoszulCohsQ1NativeRConeDisplay_perf_iff31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
