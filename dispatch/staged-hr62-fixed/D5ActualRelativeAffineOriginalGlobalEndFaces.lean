import D5ActualRelativeAffineOriginalEndRing
import D5ActualSameOriginalAffineEndRingOnOpen
import D5ActualSameOriginalAffinePullbackNatural
import D5ActualSectionsEndQCLocalization

/-! Naturality of the actual original sheaf endomorphisms on the
actual inverse affine opens, not merely naturality of chosen
primitive idempotents. The local extension is checked on the
same unit generators and hence on all target sections. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeActualRelativeSectionUnit
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X Y : Scheme.{u}} {g : Y ⟶ X} {U : X.Modules} {T : Y.Modules}

theorem originalGlobalEndOnAffine_restrict
    (η : NativeActualRelativeSectionUnit g U T)
    {W V : X.Opens} (h : V ≤ W) (h' : g ⁻¹ᵁ V ≤ g ⁻¹ᵁ W)
    (hW : η.IsActualAffineBaseChange W) (hV : η.IsActualAffineBaseChange V)
    (f : End U) (x : chartSections (g ⁻¹ᵁ W) T) :
    η.originalEndOnAffine V hV (evalLinear V U f)
        (nativeActualSectionsRestriction (g ⁻¹ᵁ W) (g ⁻¹ᵁ V) h' T x) =
      nativeActualSectionsRestriction (g ⁻¹ᵁ W) (g ⁻¹ᵁ V) h' T
        (η.originalEndOnAffine W hW (evalLinear W U f) x) := by
  let R : CommRingCat.{u} := X.presheaf.obj (op W)
  let D : CommRingCat.{u} := nativeActualPullbackRing g W
  let E : CommRingCat.{u} := nativeActualPullbackRing g V
  letI : Algebra R D := (g.app W).hom.toAlgebra
  letI : Module R (chartSections (g ⁻¹ᵁ W) T) :=
    Module.compHom (chartSections (g ⁻¹ᵁ W) T) (g.app W).hom
  letI : IsScalarTower R D (chartSections (g ⁻¹ᵁ W) T) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  letI : Algebra D E := (Y.presheaf.map (homOfLE h').op).hom.toAlgebra
  letI : Module D (chartSections (g ⁻¹ᵁ V) T) :=
    nativeActualSectionModule (g ⁻¹ᵁ W) (g ⁻¹ᵁ V) h' T
  letI : IsScalarTower D E (chartSections (g ⁻¹ᵁ V) T) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let l : chartSections (g ⁻¹ᵁ W) T →ₗ[D] chartSections (g ⁻¹ᵁ V) T :=
    nativeActualSectionsRestriction (g ⁻¹ᵁ W) (g ⁻¹ᵁ V) h' T
  let qW := η.originalEndOnAffine W hW (evalLinear W U f)
  let qV := η.originalEndOnAffine V hV (evalLinear V U f)
  let l₁ : chartSections (g ⁻¹ᵁ W) T →ₗ[D] chartSections (g ⁻¹ᵁ V) T := (qV.restrictScalars D).comp l
  let l₂ : chartSections (g ⁻¹ᵁ W) T →ₗ[D] chartSections (g ⁻¹ᵁ V) T := l.comp qW
  have base : IsBaseChange D (η.sectionAt W) := hW
  have same : l₁ = l₂ := by
    refine base.algHom_ext l₁ l₂ (fun y => ?_)
    change η.originalEndOnAffine V hV (evalLinear V U f)
        (nativeActualSectionsRestriction (g ⁻¹ᵁ W) (g ⁻¹ᵁ V) h' T (η.nat.app (op W) y)) =
      nativeActualSectionsRestriction (g ⁻¹ᵁ W) (g ⁻¹ᵁ V) h' T
        (η.originalEndOnAffine W hW (evalLinear W U f) (η.nat.app (op W) y))
    rw [actualOriginalUnit_restriction_reads η h h' y, η.originalEndOnAffine_reads, η.originalEndOnAffine_reads]
    exact (congrArg (η.nat.app (op V)) (evalLinear_restrict W V h U f y).symm).trans
      (actualOriginalUnit_restriction_reads η h h' (evalLinear W U f y)).symm
  exact LinearMap.congr_fun same x

def originalGlobalEndRingOnOpen
    (η : NativeActualRelativeSectionUnit g U T) (W : X.Opens) (base : η.IsActualAffineBaseChange W)
    {L : Y.Opens} (same : g ⁻¹ᵁ W = L) : End U →+* NativeActualEndOnOpen T L := by
  subst L
  let r : End U →+* Module.End (X.presheaf.obj (op W)) (chartSections W U) :=
    { toFun := evalLinear W U
      map_zero' := rfl
      map_one' := rfl
      map_add' _ _ := rfl
      map_mul' _ _ := rfl }
  exact (η.originalEndRingOnAffine W base).comp r

theorem originalGlobalEndRingOnOpen_reads
    (η : NativeActualRelativeSectionUnit g U T) (W : X.Opens) (base : η.IsActualAffineBaseChange W) (f : End U) :
    η.originalGlobalEndRingOnOpen W base rfl f = η.originalEndOnAffine W base (evalLinear W U f) := rfl

theorem originalGlobalEndRingOnOpen_face
    (η : NativeActualRelativeSectionUnit g U T)
    {W V : X.Opens} (h : V ≤ W) (hW : η.IsActualAffineBaseChange W) (hV : η.IsActualAffineBaseChange V)
    {L M : Y.Opens} (sameL : g ⁻¹ᵁ W = L) (sameM : g ⁻¹ᵁ V = M) (h' : M ≤ L)
    (S : Submonoid (Y.presheaf.obj (op L)))
    (rLoc : NativeActualRingLocalizes L M h' S) (mLoc : NativeActualModuleLocalizes L M h' T S)
    (r : NativeActualEndLocalization L M h' T S) (f : End U) :
    r.map (η.originalGlobalEndRingOnOpen W hW sameL f) = η.originalGlobalEndRingOnOpen V hV sameM f := by
  subst L
  subst M
  rw [η.originalGlobalEndRingOnOpen_reads, η.originalGlobalEndRingOnOpen_reads]
  obtain ⟨_, _, unique⟩ := nativeActualSectionEnd_existsUnique_on_localizedOpen
    (g ⁻¹ᵁ W) (g ⁻¹ᵁ V) h' T S rLoc mLoc (η.originalEndOnAffine W hW (evalLinear W U f))
  exact (unique _ (r.reads _)).trans ((unique _ (η.originalGlobalEndOnAffine_restrict h h' hW hV f)).symm)

theorem originalGlobalEndRingOnOpen_compares
    (η₁ : NativeActualRelativeSectionUnit g U T) {T₂ : Y.Modules} (η₂ : NativeActualRelativeSectionUnit g U T₂)
    (W : X.Opens) (h₁ : η₁.IsActualAffineBaseChange W) (h₂ : η₂.IsActualAffineBaseChange W)
    {L : Y.Opens} (same : g ⁻¹ᵁ W = L) (f : End U) :
    actualSameOriginalAffineEndRingEquivOnOpen W η₁ η₂ h₁ h₂ same
      (η₁.originalGlobalEndRingOnOpen W h₁ same f) = η₂.originalGlobalEndRingOnOpen W h₂ same f := by
  subst L
  exact η₁.originalEndRingOnAffine_compare W h₁ η₂ h₂ (evalLinear W U f)

#print axioms originalGlobalEndOnAffine_restrict
#print axioms originalGlobalEndRingOnOpen_face
#print axioms originalGlobalEndRingOnOpen_compares
end HigherReconstruction.D5ActualAffine.NativeActualRelativeSectionUnit
end
