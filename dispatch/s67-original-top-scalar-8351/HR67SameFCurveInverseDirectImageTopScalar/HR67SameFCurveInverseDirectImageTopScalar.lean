import D5ActualModuleDirectImage
import HigherReconstruction.HR67SameFCanonicalFrame
import HigherReconstruction.HR67SameFGenericSectionRead

/-! The actual inverse direct image along the same over-residue-field
curve isomorphism has the same global section scalar action. This is
a read of the actual sheaf, not an assumed equivalence of H⁰ spaces.
It does not identify the restricted VdB line with this direct image. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {k : Type u} [Field k] {C P : Scheme.{u}}
  (ρ : C ⟶ Spec (CommRingCat.of k)) (π : P ⟶ Spec (CommRingCat.of k))
  (a : C ≅ P) (G : P.Modules)

theorem nativeSameFCurveInverseDirectImageTop_smul
    (ha : a.hom ≫ π = ρ) (r : k) (x : chartSections (⊤ : P.Opens) G) :
    (letI : Module k (chartSections (⊤ : C.Opens) (nativeActualModuleDirectImage a.inv G)) :=
      nativeSameFSectionsModule ρ ⊤ (nativeActualModuleDirectImage a.inv G)
     r • (show chartSections (⊤ : C.Opens) (nativeActualModuleDirectImage a.inv G) from x)) =
    (letI : Module k (chartSections (⊤ : P.Opens) G) := nativeSameFSectionsModule π ⊤ G
     r • x) := by
  have hi : a.inv ≫ ρ = π := calc
    _ = a.inv ≫ (a.hom ≫ π) := congrArg (fun g => a.inv ≫ g) ha.symm
    _ = _ := by rw [← Category.assoc, a.inv_hom_id, Category.id_comp]
  have happ : ρ.appTop ≫ a.inv.appTop = π.appTop :=
    (Scheme.comp_appTop a.inv ρ).symm.trans
      (congrArg (fun g : P ⟶ Spec (CommRingCat.of k) => g.appTop) hi)
  have hΓ :
      ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ ρ.appTop) ≫ a.inv.appTop =
        (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ π.appTop := by
    rw [Category.assoc, happ]
  have hread : a.inv.appTop.hom (nativeActualContractionGammaHom ρ r) =
      nativeActualContractionGammaHom π r :=
    congrArg (fun g : CommRingCat.of k ⟶ P.presheaf.obj (op (⊤ : P.Opens)) => g.hom r) hΓ
  change a.inv.appTop.hom
      (nativeActualOpenBaseScalar (nativeActualContractionGammaHom ρ) (⊤ : C.Opens) r) • x =
    nativeActualOpenBaseScalar (nativeActualContractionGammaHom π) (⊤ : P.Opens) r • x
  rw [nativeSameFGlobalStructureTopScalar ρ r, nativeSameFGlobalStructureTopScalar π r, hread]

#print axioms nativeSameFCurveInverseDirectImageTop_smul
end HigherReconstruction.D5ActualAffine
end
