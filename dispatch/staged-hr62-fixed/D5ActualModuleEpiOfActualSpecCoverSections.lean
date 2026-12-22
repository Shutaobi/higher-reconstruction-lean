import D5ActualModuleSectionSurjLocalizes
import D5ActualMarkedBasisFromChartProjections
import D5ActualModuleSectionsGluing

/-! Surjectivity on the actual Spec charts of a cover suffices for
epi for the same affine-localizing module morphism. Proof uses
principal subopens of those same charts, not surjectivity on every
open or at Γ of the entire scheme. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u v

variable {X : Scheme.{u}} {M N : X.Modules} {I : Type v} {A : I → CommRingCat.{u}}

theorem nativeActualModule_epi_of_actualSpecCover_sections
    (g : M ⟶ N) (κ : ∀ i : I, Spec (A i) ⟶ X) [∀ i, IsOpenImmersion (κ i)]
    (cover : (⨆ i : I, (κ i).opensRange) = ⊤)
    (hM : nativeActualAffineQC X M) (hN : nativeActualAffineQC X N)
    (onto : ∀ i : I, Function.Surjective (fun x : chartSections (κ i).opensRange M =>
      g.val.app (op (κ i).opensRange) x)) : Epi g := by
  have basisSurj (b : Σ i : I, A i) :
      Function.Surjective (fun x : chartSections (nativeActualAtlasBasicOpen κ b) M =>
        g.val.app (op (nativeActualAtlasBasicOpen κ b)) x) :=
    nativeActualModule_sectionSurj_of_localizingSections g (κ b.1).opensRange
      (nativeActualAtlasBasicOpen κ b) (nativeActualChartBasicOpen_le (κ b.1) b.2)
      (nativeActualAtlasBasicPowers κ b) (hM (κ b.1) b.2) (hN (κ b.1) b.2) (onto b.1)
  constructor
  intro P r s same
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro V
  apply ConcreteCategory.hom_ext
  intro y
  let J := {b : Σ i : I, A i // nativeActualAtlasBasicOpen κ b ≤ V.unop}
  let W (b : J) := nativeActualAtlasBasicOpen κ b.val
  let inc (b : J) : W b ≤ V.unop := b.property
  refine nativeActualModuleSections_eq_of_restrictions P W V.unop inc
    (nativeActualAtlas_coverByBasicBelow κ cover V.unop)
    (r.val.app V y) (s.val.app V y) ?_
  intro b
  let z : chartSections (W b) N := nativeActualSectionsRestriction V.unop (W b) (inc b) N y
  obtain ⟨x, hx⟩ := basisSurj b.val z
  have hcancel : r.val.app (op (W b)) (g.val.app (op (W b)) x) =
      s.val.app (op (W b)) (g.val.app (op (W b)) x) :=
    congrArg (fun f : M ⟶ P => f.val.app (op (W b)) x) same
  calc
    _ = r.val.app (op (W b)) z := (PresheafOfModules.naturality_apply r.val (homOfLE (inc b)).op y).symm
    _ = r.val.app (op (W b)) (g.val.app (op (W b)) x) :=
      congrArg (fun q : chartSections (W b) N => r.val.app (op (W b)) q) hx.symm
    _ = s.val.app (op (W b)) (g.val.app (op (W b)) x) := hcancel
    _ = s.val.app (op (W b)) z :=
      congrArg (fun q : chartSections (W b) N => s.val.app (op (W b)) q) hx
    _ = _ := PresheafOfModules.naturality_apply s.val (homOfLE (inc b)).op y

#print axioms nativeActualModule_epi_of_actualSpecCover_sections
end HigherReconstruction.D5ActualAffine
end
