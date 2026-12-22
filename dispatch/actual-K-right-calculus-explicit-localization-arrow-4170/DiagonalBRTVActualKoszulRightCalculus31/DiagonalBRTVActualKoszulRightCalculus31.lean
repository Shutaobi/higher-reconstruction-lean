import HigherReconstruction.DiagonalBRTVActualKoszulHPullCover31
import HigherReconstruction.DiagonalBRTVActualKoszulQuasiPrecancel31
import HigherReconstruction.DiagonalBRTVActualKoszulHomotopyCongruence31
import HigherReconstruction.DiagonalBRTVActualKoszulHomotopyDenominator31
import Mathlib.CategoryTheory.Localization.CalculusOfFractions

/-! Right fractions (denominator on the source) in the original
bounded strict K homotopy quotient. The Ore operation is the native
homotopy pullback and cancellation uses two genuine signed fibres.
No equivalence between the native R and K derived categories is
assumed or established by this result. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian CategoryTheory
universe u
variable {k I : Type u} [Field k] (F : P k I)

theorem nativeKoszulHomotopyQuasi_iff_isIso31 {A B : NativeKoszulHomotopyCat31 F}
    (f : A ⟶ B) :
    nativeKoszulHomotopyQuasi31 F f ↔ IsIso ((nativeKoszulHomotopyToDerived31 F).map f) := by
  cases A with
  | mk A =>
    cases B with
    | mk B =>
      obtain ⟨g,rfl⟩ := (nativeKoszulHomotopyProjection31 F).map_surjective f
      rw [nativeKoszulHomotopyQuasi_map_iff31,nativeKoszulHomotopyToDerived_map31,
        nativeKoszul_q31_isIso_iff_quasi31]

instance nativeKoszulHomotopy_rightCalculus31 :
    (nativeKoszulHomotopyQuasi31 F).HasRightCalculusOfFractions where
  id_mem A := by
    apply (nativeKoszulHomotopyQuasi_iff_isIso31 F (𝟙 A)).mpr
    rw [(nativeKoszulHomotopyToDerived31 F).map_id]
    infer_instance
  comp_mem f g hf hg := by
    haveI := (nativeKoszulHomotopyQuasi_iff_isIso31 F f).mp hf
    haveI := (nativeKoszulHomotopyQuasi_iff_isIso31 F g).mp hg
    apply (nativeKoszulHomotopyQuasi_iff_isIso31 F (f ≫ g)).mpr
    rw [Functor.map_comp]
    infer_instance
  exists_rightFraction := by
    intro X Y φ
    cases X with
    | mk X =>
      cases Y with
      | mk Y =>
        obtain ⟨⟨Z⟩,f,s,hs,rfl⟩ := MorphismProperty.LeftFraction.cases φ
        obtain ⟨f₀,rfl⟩ := (nativeKoszulHomotopyProjection31 F).map_surjective f
        obtain ⟨s₀,rfl⟩ := (nativeKoszulHomotopyProjection31 F).map_surjective s
        have hs₀ := (nativeKoszulHomotopyQuasi_map_iff31 F s₀).mp hs
        let T := nativeKoszulHPull31 f₀ s₀
        let u := nativeKoszulHPull_left31 f₀ s₀
        let v := nativeKoszulHPull_right31 f₀ s₀
        have hu : quasi31 F u := (nativeKoszulHPull_cover31 f₀ s₀ hs₀).quasi
        refine ⟨MorphismProperty.RightFraction.mk
          (X' := (nativeKoszulHomotopyProjection31 F).obj T)
          ((nativeKoszulHomotopyProjection31 F).map u)
          ((nativeKoszulHomotopyQuasi_map_iff31 F u).mpr hu)
          ((nativeKoszulHomotopyProjection31 F).map v),?_⟩
        rw [← Functor.map_comp,← Functor.map_comp]
        exact (nativeKoszulHomotopy_eq_iff31 (u ≫ f₀) (v ≫ s₀)).mpr
          (nativeKoszulHPull_homotopy31 f₀ s₀)
  ext := by
    intro X Y Z f g s hs he
    cases X with
    | mk X =>
      cases Y with
      | mk Y =>
        cases Z with
        | mk Z =>
          obtain ⟨f₀,rfl⟩ := (nativeKoszulHomotopyProjection31 F).map_surjective f
          obtain ⟨g₀,rfl⟩ := (nativeKoszulHomotopyProjection31 F).map_surjective g
          obtain ⟨s₀,rfl⟩ := (nativeKoszulHomotopyProjection31 F).map_surjective s
          rw [← Functor.map_comp,← Functor.map_comp] at he
          have hh := (nativeKoszulHomotopy_eq_iff31 (f₀ ≫ s₀) (g₀ ≫ s₀)).mp he
          obtain ⟨U,t,ht,_,hq⟩ := nativeKoszulQuasiPrecancel31 s₀
            ((nativeKoszulHomotopyQuasi_map_iff31 F s₀).mp hs) f₀ g₀ hh
          refine ⟨(nativeKoszulHomotopyProjection31 F).obj U,
            (nativeKoszulHomotopyProjection31 F).map t,
            (nativeKoszulHomotopyQuasi_map_iff31 F t).mpr ht,?_⟩
          rw [← Functor.map_comp,← Functor.map_comp]
          exact (nativeKoszulHomotopy_eq_iff31 (t ≫ f₀) (t ≫ g₀)).mpr hq

#print axioms nativeKoszulHomotopyQuasi_iff_isIso31
#print axioms nativeKoszulHomotopy_rightCalculus31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
