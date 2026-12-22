import HigherReconstruction.DiagonalBRTVNativePerfStableFst31
import HigherReconstruction.DiagonalBRTVOriginalProjectionCategory31

/-! Stable equality of two genuine ordinary maps in the actual qPerf.
The proof uses a split perfect denominator, not an additive structure
assumed on the Mathlib localization. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open CategoryTheory BoundedCoh
open SYStalk.StalkBounded
universe u
variable {R : Type u} [CommRing R]
set_option maxHeartbeats 850000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

abbrev originalStalkPerfFunctor31 (R : Type u) [CommRing R] :
    OriginalCohCat31 R ⥤ SecondDerived31 R :=
  OriginalCohCat31.stalkFunctor31 R ⋙ qAc R ⋙ qPerf31 R

theorem originalStalkPerf_stable_eq31 {M N : Coh R}
    (f g : M.M →ₗ[R] N.M) (P : Coh R) (hP : Module.Projective R P.M)
    (u : M.M →ₗ[R] P.M) (v : P.M →ₗ[R] N.M)
    (he : f-g = v.comp u) :
    (originalStalkPerfFunctor31 R).map (show (⟨M⟩ : OriginalCohCat31 R) ⟶ ⟨N⟩ from f) =
      (originalStalkPerfFunctor31 R).map (show (⟨M⟩ : OriginalCohCat31 R) ⟶ ⟨N⟩ from g) := by
  let X : OriginalCohCat31 R := ⟨M⟩
  let Y : OriginalCohCat31 R := ⟨N⟩
  let Z : OriginalCohCat31 R := ⟨stableProdCoh31 M P⟩
  let L := originalStalkPerfFunctor31 R
  let i₀ : X ⟶ Z := LinearMap.id.prod (0 : M.M →ₗ[R] P.M)
  let iᵤ : X ⟶ Z := LinearMap.id.prod u
  let p : Z ⟶ X := stableProdFst31 M P
  let a : Z ⟶ Y := g.coprod v
  letI : IsIso (L.map p) :=
    qPerf31_inverts_native _ (stableStalkFst_perfect31 M P hP)
  have h0 : i₀ ≫ p = 𝟙 X := LinearMap.ext fun _ => rfl
  have hu : iᵤ ≫ p = 𝟙 X := LinearMap.ext fun _ => rfl
  have hi : L.map iᵤ = L.map i₀ := by
    apply (cancel_mono (L.map p)).1
    rw [← L.map_comp,← L.map_comp,hu,h0]
  have hga : i₀ ≫ a = (show X ⟶ Y from g) := by
    apply LinearMap.ext
    intro x
    change g x + v 0 = g x
    rw [map_zero,add_zero]
  have hfa : iᵤ ≫ a = (show X ⟶ Y from f) := by
    apply LinearMap.ext
    intro x
    change g x + v (u x) = f x
    have h : f x - g x = v (u x) := LinearMap.congr_fun he x
    rw [← h,add_comm,sub_add_cancel]
  change L.map (show X ⟶ Y from f) = L.map (show X ⟶ Y from g)
  calc
    _ = L.map (iᵤ ≫ a) := congrArg L.map hfa.symm
    _ = L.map iᵤ ≫ L.map a := L.map_comp iᵤ a
    _ = L.map i₀ ≫ L.map a := congrArg (fun q => q ≫ L.map a) hi
    _ = L.map (i₀ ≫ a) := (L.map_comp i₀ a).symm
    _ = _ := congrArg L.map hga

#print axioms originalStalkPerf_stable_eq31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
