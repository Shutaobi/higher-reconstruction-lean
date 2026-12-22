import HigherReconstruction.DiagonalBRTVActualKoszulDerivedRawFaith31
import HigherReconstruction.DiagonalBRTVNativeLeftRoof31

/-! Faithfulness on every arrow of the original R first localization.
The common target denominator is the already verified ordinary
native homotopy-pushout denominator, not a new derived-category
identification. It reduces the question to the two actual raw maps. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian DiagonalTower BoundedCoh KoszulBounded31 CategoryTheory
open BoundedCoh.NativeLeftRoof31 (every_arrow_has_native_left_roof)
open BoundedCoh.NativePushout31 (pushout31 pushInA31 pushInB31 pushInB_quasi31 pushout_qAc_square31)
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
variable [IsDomain (P k I)] [IsNoetherianRing (P k I)] (hF : F ≠ 0)

include hF in
theorem nativeKoszulDerived_faithful31 : (nativeKoszulDerived31 s).Faithful where
  map_injective := by
    intro X Y x y h
    obtain ⟨A,rfl⟩ := (Localization.Construction.objEquiv (quasiIso R)).surjective X
    obtain ⟨B,rfl⟩ := (Localization.Construction.objEquiv (quasiIso R)).surjective Y
    let L := qAc R
    let G := nativeKoszulDerived31 s
    obtain ⟨U,a₁,s₁,hs₁,hx⟩ := every_arrow_has_native_left_roof x
    obtain ⟨V,a₂,s₂,hs₂,hy⟩ := every_arrow_has_native_left_roof y
    let P₀ := pushout31 (show Chain B.cochain U.cochain from s₁) (show Chain B.cochain V.cochain from s₂)
    let j₁ : U ⟶ P₀ := pushInA31 s₁ s₂
    let j₂ : V ⟶ P₀ := pushInB31 s₁ s₂
    let u := s₂ ≫ j₂
    have hj₂ : quasiIso R j₂ := pushInB_quasi31 s₁ s₂ hs₁
    have hu : quasiIso R u := (show Quasi j₂ from hj₂).comp hs₂
    letI : IsIso (L.map u) := qAc_inverts u hu
    have hp : L.map s₂ ≫ L.map j₂ = L.map s₁ ≫ L.map j₁ := pushout_qAc_square31 s₁ s₂
    have h₁ : x ≫ L.map u = L.map (a₁ ≫ j₁) := by
      change x ≫ L.map (s₂ ≫ j₂) = L.map (a₁ ≫ j₁)
      rw [L.map_comp s₂ j₂,hp,← Category.assoc,hx,L.map_comp a₁ j₁]
    have h₂ : y ≫ L.map u = L.map (a₂ ≫ j₂) := by
      change y ≫ L.map (s₂ ≫ j₂) = L.map (a₂ ≫ j₂)
      rw [L.map_comp s₂ j₂,← Category.assoc,hy,L.map_comp a₂ j₂]
    have hG : (q31 F).map (nativeKoszulHom31 s (a₁ ≫ j₁)) =
        (q31 F).map (nativeKoszulHom31 s (a₂ ≫ j₂)) := by
      rw [← nativeKoszulDerived_map31 s (a₁ ≫ j₁),← nativeKoszulDerived_map31 s (a₂ ≫ j₂)]
      change G.map (L.map (a₁ ≫ j₁)) = G.map (L.map (a₂ ≫ j₂))
      rw [← h₁,← h₂,G.map_comp,G.map_comp,h]
    apply (cancel_mono (L.map u)).mp
    exact h₁.trans ((nativeKoszulDerived_reflects_rawEq31 s hF (a₁ ≫ j₁) (a₂ ≫ j₂) hG).trans h₂.symm)

#print axioms nativeKoszulDerived_faithful31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
