import HigherReconstruction.HR67SameFOriginalOrdinaryClosedFibreFaceCartesian
import HROriginalKMNativePullbackRange

/-! The literal ordinary face has exactly the inverse image of the
old affine open. This is an image statement about the actual ordinary
closed-fibre face, before passing to any overlap cover or reduction. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.HROriginalKMNativePullbackRange
universe u
variable {X : Scheme.{u}} {R A B : CommRingCat.{u}} [IsLocalRing R]
  (f : X ⟶ Spec R) (U W : X.Opens) (h : W ≤ U)

theorem nativeSameFOpenSpecGammaIncl_open (e : Spec A ≅ (U : Scheme)) :
    IsOpenImmersion (nativeSameFOpenSpecGammaIncl U e) := by
  unfold nativeSameFOpenSpecGammaIncl
  infer_instance

theorem nativeSameFOpenSpecGammaIncl_range (e : Spec A ≅ (U : Scheme)) :
    Set.range (nativeSameFOpenSpecGammaIncl U e).base = (U : Set X) := by
  let c := nativeSameFOpenChartSectionIso U e
  have h₁ := Scheme.Hom.opensRange_comp_of_isIso (Spec.map c.inv) (e.hom ≫ U.ι)
  have h₂ := Scheme.Hom.opensRange_comp_of_isIso e.hom U.ι
  exact congrArg (fun V : X.Opens => (V : Set X)) (h₁.trans (h₂.trans U.opensRange_ι))

local instance nativeSameFOrdinaryFaceRangeChartCommRing (V : X.Opens) : CommRing (chartRing V) :=
  inferInstanceAs (CommRing (X.presheaf.obj (op V)))

theorem nativeSameFClosedFibreFaceRange_overAffine
    (eU : Spec A ≅ (U : Scheme)) (eW : Spec B ≅ (W : Scheme)) :
    Set.range (Spec.map (CommRingCat.ofHom (nativeSameFClosedFibreFaceRead f U W h))).base =
      (nativeSameFClosedFibreOpenToOld f U eU).base ⁻¹' (W : Set X) := by
  let d := Spec.map (X.presheaf.map (homOfLE h).op)
  let jU := nativeSameFOpenSpecGammaIncl U eU
  let jW := nativeSameFOpenSpecGammaIncl W eW
  let qU := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (nativeSameFClosedFibreChartIdeal f U)))
  let m := Spec.map (CommRingCat.ofHom (nativeSameFClosedFibreFaceRead f U W h))
  letI : IsOpenImmersion jU := nativeSameFOpenSpecGammaIncl_open U eU
  have comp : d ≫ jU = jW := nativeSameFOpenSpecGammaIncl_face U W h eU eW
  letI : IsOpenImmersion (d ≫ jU) := by
    rw [comp]
    exact nativeSameFOpenSpecGammaIncl_open W eW
  letI : IsOpenImmersion d := IsOpenImmersion.of_comp d jU
  have imageW : Set.range jW.base = (W : Set X) := nativeSameFOpenSpecGammaIncl_range W eW
  have imageD : Set.range d.base = jU.base ⁻¹' (W : Set X) := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      change jU.base (d.base y) ∈ (W : Set X)
      rw [← Scheme.comp_base_apply, comp, ← imageW]
      exact ⟨y, rfl⟩
    · intro hx
      change jU.base x ∈ (W : Set X) at hx
      obtain ⟨y, hy⟩ := (imageW.symm ▸ hx)
      refine ⟨y, jU.isOpenEmbedding.injective ?_⟩
      rw [← Scheme.comp_base_apply, comp, hy]
  have imageM : Set.range m.base = qU.base ⁻¹' Set.range d.base :=
    nativePullback_range (nativeSameFClosedFibreFace_isPullback_overAffine f U W h eU eW)
  change Set.range m.base = (qU ≫ jU).base ⁻¹' (W : Set X)
  calc
    _ = qU.base ⁻¹' Set.range d.base := imageM
    _ = qU.base ⁻¹' (jU.base ⁻¹' (W : Set X)) :=
      congrArg (fun S : Set (Spec (Γ(X, U))) => qU.base ⁻¹' S) imageD
    _ = _ := Set.ext fun x => by
      change jU.base (qU.base x) ∈ (W : Set X) ↔ (qU ≫ jU).base x ∈ (W : Set X)
      rw [Scheme.comp_base_apply]
      exact Iff.rfl

#print axioms nativeSameFOpenSpecGammaIncl_open
#print axioms nativeSameFOpenSpecGammaIncl_range
#print axioms nativeSameFClosedFibreFaceRange_overAffine
end HigherReconstruction.D5ActualAffine
end
